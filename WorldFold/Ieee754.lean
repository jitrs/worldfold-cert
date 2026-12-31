import WorldFold.Basic

/-!
  `WorldFold.Ieee754` — Pure Boundary Bridge from raw IEEE-754 `UInt64` (`f64`) / `UInt32` (`f32`)
  bit patterns to exact dyadic integers `m * 2^e` and bounded-shift `ScaledInt` vectors/matrices.

  Design invariants (Boundary Bridge, non-intrusive):
  - Mathematical kernels (`QpKkt`, `LpDual`, `Cholesky`, `Spline`, etc.) remain pure `Int`.
  - `Ieee754` verifies at the boundary that raw `UInt64`/`UInt32` bits are finite (non-NaN, non-Inf),
    decode exactly to `(mantissa, exp2)`, and align to a shared base exponent `eBase` with a bounded
    decoded-exponent shift window (`0 ≤ exp2 - eBase ≤ maxBridgeShift = 64` for non-zero entries),
    bounding big-integer bit-width growth in kernel reduction (note: subnormals share `exp2 = -1074`
    / `-149` with 52 / 23 bits of internal significand range, while non-zero inputs whose decoded
    `exp2` span exceeds 64 require multi-scale splitting).
  - Signed zero `-0.0` decodes to mantissa `0` (exact real value `0`); the sign bit of `-0.0` is
    intentionally erased in exact real/dyadic semantics.
  - Chains cleanly into any mathematical kernel via `WorldFold.Compose`.
-/

namespace WorldFold.Ieee754

/-- Maximum permitted binary alignment shift `exp2 - eBase ≤ 64` for non-zero entries (bounds
    big-integer bit-width growth and restricts decoded `exp2` spread in a single bridge vector). -/
def maxBridgeShift : Nat := 64

/-! ### Generic Dyadic Alignment & Structural O(n) / O(m·n) Bridge Helpers -/

/-- Generic exact boundary-bridge proposition for a dyadic-decoded floating-point value
    aligned to `2^eBase`: finite, and either exact zero or `∃ k ≤ maxBridgeShift` with
    `exp2 = eBase + k ∧ mantissa * 2^k = scaledVal`. -/
def DyadicAligned (isFinite : Bool) (decoded : Int × Int) (eBase : Int) (scaledVal : Int) : Prop :=
  isFinite = true ∧
  ((decoded.1 = 0 ∧ scaledVal = 0) ∨
   ∃ k : Nat, k ≤ maxBridgeShift ∧
     decoded.2 = eBase + (k : Int) ∧
     decoded.1 * ((2 : Int) ^ k) = scaledVal)

/-- Executable checker for `DyadicAligned`. -/
private def dyadicAlignedCheck (isFinite : Bool) (decoded : Int × Int) (eBase : Int) (scaledVal : Int) : Bool :=
  isFinite &&
  let (m, e) := decoded
  if m == 0 then
    decide (scaledVal = 0)
  else
    let diff := e - eBase
    decide (0 ≤ diff) &&
    decide (diff ≤ (maxBridgeShift : Int)) &&
    decide (m * ((2 : Int) ^ diff.toNat) = scaledVal)

private theorem dyadicAligned_sound (isFinite : Bool) (decoded : Int × Int) (eBase : Int) (scaledVal : Int)
    (h : dyadicAlignedCheck isFinite decoded eBase scaledVal = true) :
    DyadicAligned isFinite decoded eBase scaledVal := by
  unfold dyadicAlignedCheck at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  dsimp only at h2
  by_cases hm : decoded.1 = 0
  · left
    have hbeq : (decoded.1 == 0) = true := beq_iff_eq.mpr hm
    rw [hbeq] at h2
    simp only [↓reduceIte] at h2
    exact ⟨hm, of_decide_eq_true h2⟩
  · right
    have hbeq : (decoded.1 == 0) = false := beq_false_of_ne hm
    rw [hbeq] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [Bool.and_eq_true, Bool.and_eq_true] at h2
    have hge : 0 ≤ decoded.2 - eBase := of_decide_eq_true h2.1.1
    have hle : decoded.2 - eBase ≤ (maxBridgeShift : Int) := of_decide_eq_true h2.1.2
    have heq : decoded.1 * ((2 : Int) ^ (decoded.2 - eBase).toNat) = scaledVal :=
      of_decide_eq_true h2.2
    exact ⟨(decoded.2 - eBase).toNat, by omega, by omega, heq⟩

/-- Structural O(n) traversal dual-list vector bridge checker (avoids O(n²) `List.getD` reduction). -/
private def bridgeVecSteps {α : Type} (check : α → Int → Bool) :
    Nat → List α → List Int → Bool
  | 0, [], [] => true
  | k + 1, a :: as, v :: vs => check a v && bridgeVecSteps check k as vs
  | _, _, _ => false

private theorem bridgeVecSteps_sound {α : Type} (defaultA : α)
    (check : α → Int → Bool) (P : α → Int → Prop)
    (hsound : ∀ a v, check a v = true → P a v) :
    ∀ (n : Nat) (rawBits : List α) (scaledVec : List Int),
    bridgeVecSteps check n rawBits scaledVec = true →
    rawBits.length = n ∧ scaledVec.length = n ∧
    ∀ i, i < n → P (rawBits.getD i defaultA) (vecGet scaledVec i)
  | 0, [], [], _ =>
    ⟨rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | 0, _ :: _, _, h => Bool.noConfusion h
  | 0, [], _ :: _, h => Bool.noConfusion h
  | _ + 1, [], _, h => Bool.noConfusion h
  | _ + 1, _ :: _, [], h => Bool.noConfusion h
  | k + 1, a :: as, v :: vs, h => by
    unfold bridgeVecSteps at h
    rw [Bool.and_eq_true] at h
    rcases bridgeVecSteps_sound defaultA check P hsound k as vs h.2 with ⟨hl1, hl2, hall⟩
    refine ⟨by simp [hl1], by simp [hl2], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, vecGet]
      exact hsound a v h.1
    | succ j =>
      simp only [List.getD_cons_succ, vecGet]
      exact hall j (Nat.lt_of_succ_lt_succ hi)

/-- Structural O(m + m·n) traversal dual-list matrix bridge checker
    (avoids O(m² + m·n²) `List.getD` reduction; parameter order `(m, n)` matches `F64MatBridge`). -/
private def bridgeMatSteps {α : Type} (check : α → Int → Bool) :
    Nat → Nat → List (List α) → List (List Int) → Bool
  | 0, _, [], [] => true
  | k + 1, n, r :: rs, v :: vs =>
    bridgeVecSteps check n r v && bridgeMatSteps check k n rs vs
  | _, _, _, _ => false

private theorem bridgeMatSteps_sound {α : Type} (defaultA : α)
    (check : α → Int → Bool) (P : α → Int → Prop)
    (hsound : ∀ a v, check a v = true → P a v) :
    ∀ (m n : Nat) (rawBits : List (List α)) (scaledMat : List (List Int)),
    bridgeMatSteps check m n rawBits scaledMat = true →
    rawBits.length = m ∧ scaledMat.length = m ∧
    ∀ i, i < m →
      (rawBits.getD i []).length = n ∧ (scaledMat.getD i []).length = n ∧
      ∀ j, j < n → P ((rawBits.getD i []).getD j defaultA) (vecGet (scaledMat.getD i []) j)
  | 0, _, [], [], _ =>
    ⟨rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | 0, _, _ :: _, _, h => Bool.noConfusion h
  | 0, _, [], _ :: _, h => Bool.noConfusion h
  | _ + 1, _, [], _, h => Bool.noConfusion h
  | _ + 1, _, _ :: _, [], h => Bool.noConfusion h
  | k + 1, n, r :: rs, v :: vs, h => by
    unfold bridgeMatSteps at h
    rw [Bool.and_eq_true] at h
    rcases bridgeMatSteps_sound defaultA check P hsound k n rs vs h.2 with ⟨hl1, hl2, hall⟩
    refine ⟨by simp [hl1], by simp [hl2], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      exact bridgeVecSteps_sound defaultA check P hsound n r v h.1
    | succ j =>
      simp only [List.getD_cons_succ]
      exact hall j (Nat.lt_of_succ_lt_succ hi)

/-! ### IEEE-754 binary64 (`UInt64`) Exact Bit Decoding -/

/-- Sign bit of IEEE-754 binary64 (`true` = negative). -/
def f64Sign (bits : UInt64) : Bool :=
  (bits >>> 63) != 0

/-- Raw 11-bit biased exponent of IEEE-754 binary64 (`0 .. 2047`). -/
def f64ExpBits (bits : UInt64) : Nat :=
  ((bits >>> 52) &&& 0x7FF).toNat

/-- Raw 52-bit significand fraction of IEEE-754 binary64. -/
def f64FracBits (bits : UInt64) : Nat :=
  (bits &&& 0xFFFFFFFFFFFFF).toNat

/-- Predicate that a binary64 bit pattern is finite (neither `±Inf` nor `NaN`). -/
def f64IsFinite (bits : UInt64) : Bool :=
  decide (f64ExpBits bits < 2047)

/-- Independent arithmetic bit-decomposition theorem for IEEE-754 binary64 bit-field extraction
    (sign / exp / frac), eliminating self-referential shift/mask extraction gaps. -/
theorem f64_bit_decomposition (bits : UInt64) :
    f64Sign bits = decide (bits.toNat / 2 ^ 63 = 1) ∧
    f64ExpBits bits = (bits.toNat / 2 ^ 52) % 2048 ∧
    f64FracBits bits = bits.toNat % 2 ^ 52 ∧
    bits.toNat =
      (if f64Sign bits then 2 ^ 63 else 0) +
      f64ExpBits bits * 2 ^ 52 +
      f64FracBits bits := by
  have hlt : bits.toNat < 2 ^ 64 := bits.toBitVec.isLt
  have hfrac : f64FracBits bits = bits.toNat % 2 ^ 52 := by
    unfold f64FracBits
    have hmask : (0xFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 := by decide
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hexp : f64ExpBits bits = (bits.toNat / 2 ^ 52) % 2048 := by
    unfold f64ExpBits
    have hmask : (0x7FF : UInt64).toNat = 2 ^ 11 - 1 := by decide
    have hsh : (bits >>> 52).toNat = bits.toNat / 2 ^ 52 := by
      rw [UInt64.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hsh]
  have hsign : f64Sign bits = decide (bits.toNat / 2 ^ 63 = 1) := by
    unfold f64Sign
    have hsh : (bits >>> 63).toNat = bits.toNat / 2 ^ 63 := by
      rw [UInt64.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    have hdiv : bits.toNat / 2 ^ 63 = 0 ∨ bits.toNat / 2 ^ 63 = 1 := by omega
    rcases hdiv with h0 | h1
    · have hz : bits >>> 63 = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change (bits >>> 63).toNat = 0; omega))
      simp [hz, h0]
    · have hne : bits >>> 63 ≠ 0 := by
        intro hz
        have : (bits >>> 63).toNat = 0 := by rw [hz]; rfl
        omega
      simp [hne, h1]
  refine ⟨hsign, hexp, hfrac, ?_⟩
  rw [hsign, hexp, hfrac]
  by_cases hs : bits.toNat / 2 ^ 63 = 1
  · simp [hs]; omega
  · simp [hs]; omega

/-- Exact dyadic decoding of a finite binary64 bit pattern into `(mantissa, exp2)`
    representing the exact real value `mantissa * 2^exp2`.
    Note: callers should guard with `f64IsFinite` or use `decodeF64?`. -/
def decodeF64 (bits : UInt64) : Int × Int :=
  let eb := f64ExpBits bits
  let fb := f64FracBits bits
  let mag : Nat := if eb == 0 then fb else (2 ^ 52) + fb
  let exp2 : Int := if eb == 0 then -1074 else (eb : Int) - 1075
  let mant : Int := if f64Sign bits then -(mag : Int) else (mag : Int)
  (mant, exp2)

/-- Finiteness-checked binary64 decoder returning `none` on `±Inf` and `NaN`. -/
def decodeF64? (bits : UInt64) : Option (Int × Int) :=
  if f64IsFinite bits then some (decodeF64 bits) else none

/-- Exact boundary-bridge proposition for a single `f64` bit pattern aligned to `2^eBase`. -/
def F64Aligned (eBase : Int) (bits : UInt64) (scaledVal : Int) : Prop :=
  DyadicAligned (f64IsFinite bits) (decodeF64 bits) eBase scaledVal

/-- Executable checker for `F64Aligned`. -/
def f64AlignedCheck (eBase : Int) (bits : UInt64) (scaledVal : Int) : Bool :=
  dyadicAlignedCheck (f64IsFinite bits) (decodeF64 bits) eBase scaledVal

theorem f64Aligned_sound (eBase : Int) (bits : UInt64) (scaledVal : Int)
    (h : f64AlignedCheck eBase bits scaledVal = true) :
    F64Aligned eBase bits scaledVal :=
  dyadicAligned_sound (f64IsFinite bits) (decodeF64 bits) eBase scaledVal h

/-- Boundary bridge proposition for a vector of `n` binary64 bit patterns. -/
def F64VecBridge (n : Nat) (eBase : Int) (rawBits : List UInt64) (scaledVec : List Int) : Prop :=
  rawBits.length = n ∧ scaledVec.length = n ∧
  ∀ i, i < n → F64Aligned eBase (rawBits.getD i 0) (vecGet scaledVec i)

/-- Total arithmetic decoding equation for `decodeF64` directly from `bits.toNat`,
    covering subnormal (`eb = 0`, `exp2 = -1074`) and normal (`eb ≠ 0`, implicit leading bit `2^52`,
    bias `1023 + 52 = 1075`) branches (for finite-guarded ISO/IEC 60559 semantics see `decodeF64?_spec`). -/
theorem decodeF64_spec (bits : UInt64) :
    let u : Nat := bits.toNat
    let s : Nat := u / 2 ^ 63
    let eb : Nat := (u / 2 ^ 52) % 2048
    let fb : Nat := u % 2 ^ 52
    let mag : Nat := if eb = 0 then fb else 2 ^ 52 + fb
    let exp2 : Int := if eb = 0 then -1074 else (eb : Int) - 1075
    decodeF64 bits = (if s = 1 then -(mag : Int) else (mag : Int), exp2) := by
  rcases f64_bit_decomposition bits with ⟨hs, he, hf, _⟩
  unfold decodeF64
  dsimp only
  rw [hs, he, hf]
  by_cases h1 : bits.toNat / 2 ^ 63 = 1 <;> by_cases h0 : (bits.toNat / 2 ^ 52) % 2048 = 0 <;>
    simp only [h1, h0, decide_true, decide_false, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]

/-- Finiteness-guarded ISO/IEC 60559 decoding specification for `decodeF64?`:
    returns `none` iff biased exponent `eb = 2047` (`±Inf`/`NaN`), and `some (mant, exp2)`
    matching exact subnormal/normal binary64 arithmetic otherwise. -/
theorem decodeF64?_spec (bits : UInt64) :
    let u : Nat := bits.toNat
    let s : Nat := u / 2 ^ 63
    let eb : Nat := (u / 2 ^ 52) % 2048
    let fb : Nat := u % 2 ^ 52
    let mag : Nat := if eb = 0 then fb else 2 ^ 52 + fb
    let exp2 : Int := if eb = 0 then -1074 else (eb : Int) - 1075
    decodeF64? bits =
      if eb < 2047 then some (if s = 1 then -(mag : Int) else (mag : Int), exp2) else none := by
  unfold decodeF64? f64IsFinite
  rcases f64_bit_decomposition bits with ⟨_, he, _, _⟩
  have hdec := decodeF64_spec bits
  dsimp only at hdec ⊢
  rw [he, hdec]
  by_cases hfin : (bits.toNat / 2 ^ 52) % 2048 < 2047 <;>
    simp only [hfin, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Executable O(n) structural-traversal checker for `F64VecBridge`. -/
def f64VecBridgeCheck (n : Nat) (eBase : Int) (rawBits : List UInt64) (scaledVec : List Int) : Bool :=
  bridgeVecSteps (f64AlignedCheck eBase) n rawBits scaledVec

theorem f64VecBridge_sound (n : Nat) (eBase : Int)
    (rawBits : List UInt64) (scaledVec : List Int)
    (h : f64VecBridgeCheck n eBase rawBits scaledVec = true) :
    F64VecBridge n eBase rawBits scaledVec :=
  bridgeVecSteps_sound 0 (f64AlignedCheck eBase) (F64Aligned eBase)
    (f64Aligned_sound eBase) n rawBits scaledVec h

/-- Boundary bridge proposition for an `m × n` matrix of binary64 bit patterns. -/
def F64MatBridge (m n : Nat) (eBase : Int)
    (rawBits : List (List UInt64)) (scaledMat : List (List Int)) : Prop :=
  rawBits.length = m ∧ scaledMat.length = m ∧
  ∀ i, i < m → F64VecBridge n eBase (rawBits.getD i []) (scaledMat.getD i [])

/-- Executable O(m + m·n) structural-traversal checker for `F64MatBridge`. -/
def f64MatBridgeCheck (m n : Nat) (eBase : Int)
    (rawBits : List (List UInt64)) (scaledMat : List (List Int)) : Bool :=
  bridgeMatSteps (f64AlignedCheck eBase) m n rawBits scaledMat

theorem f64MatBridge_sound (m n : Nat) (eBase : Int)
    (rawBits : List (List UInt64)) (scaledMat : List (List Int))
    (h : f64MatBridgeCheck m n eBase rawBits scaledMat = true) :
    F64MatBridge m n eBase rawBits scaledMat :=
  bridgeMatSteps_sound 0 (f64AlignedCheck eBase) (F64Aligned eBase)
    (f64Aligned_sound eBase) m n rawBits scaledMat h

/-! ### IEEE-754 binary32 (`UInt32`) Exact Bit Decoding -/

/-- Sign bit of IEEE-754 binary32 (`true` = negative). -/
def f32Sign (bits : UInt32) : Bool :=
  (bits >>> 31) != 0

/-- Raw 8-bit biased exponent of IEEE-754 binary32 (`0 .. 255`). -/
def f32ExpBits (bits : UInt32) : Nat :=
  ((bits >>> 23) &&& 0xFF).toNat

/-- Raw 23-bit significand fraction of IEEE-754 binary32. -/
def f32FracBits (bits : UInt32) : Nat :=
  (bits &&& 0x7FFFFF).toNat

/-- Predicate that a binary32 bit pattern is finite (neither `±Inf` nor `NaN`). -/
def f32IsFinite (bits : UInt32) : Bool :=
  decide (f32ExpBits bits < 255)

/-- Independent arithmetic bit-decomposition theorem for IEEE-754 binary32 bit-field extraction
    (sign / exp / frac), eliminating self-referential shift/mask extraction gaps. -/
theorem f32_bit_decomposition (bits : UInt32) :
    f32Sign bits = decide (bits.toNat / 2 ^ 31 = 1) ∧
    f32ExpBits bits = (bits.toNat / 2 ^ 23) % 256 ∧
    f32FracBits bits = bits.toNat % 2 ^ 23 ∧
    bits.toNat =
      (if f32Sign bits then 2 ^ 31 else 0) +
      f32ExpBits bits * 2 ^ 23 +
      f32FracBits bits := by
  have hlt : bits.toNat < 2 ^ 32 := bits.toBitVec.isLt
  have hfrac : f32FracBits bits = bits.toNat % 2 ^ 23 := by
    unfold f32FracBits
    have hmask : (0x7FFFFF : UInt32).toNat = 2 ^ 23 - 1 := by decide
    rw [UInt32.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hexp : f32ExpBits bits = (bits.toNat / 2 ^ 23) % 256 := by
    unfold f32ExpBits
    have hmask : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
    have hsh : (bits >>> 23).toNat = bits.toNat / 2 ^ 23 := by
      rw [UInt32.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    rw [UInt32.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hsh]
  have hsign : f32Sign bits = decide (bits.toNat / 2 ^ 31 = 1) := by
    unfold f32Sign
    have hsh : (bits >>> 31).toNat = bits.toNat / 2 ^ 31 := by
      rw [UInt32.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    have hdiv : bits.toNat / 2 ^ 31 = 0 ∨ bits.toNat / 2 ^ 31 = 1 := by omega
    rcases hdiv with h0 | h1
    · have hz : bits >>> 31 = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change (bits >>> 31).toNat = 0; omega))
      simp [hz, h0]
    · have hne : bits >>> 31 ≠ 0 := by
        intro hz
        have : (bits >>> 31).toNat = 0 := by rw [hz]; rfl
        omega
      simp [hne, h1]
  refine ⟨hsign, hexp, hfrac, ?_⟩
  rw [hsign, hexp, hfrac]
  by_cases hs : bits.toNat / 2 ^ 31 = 1
  · simp [hs]; omega
  · simp [hs]; omega

/-- Exact dyadic decoding of a finite binary32 bit pattern into `(mantissa, exp2)`
    representing the exact real value `mantissa * 2^exp2`.
    Note: callers should guard with `f32IsFinite` or use `decodeF32?`. -/
def decodeF32 (bits : UInt32) : Int × Int :=
  let eb := f32ExpBits bits
  let fb := f32FracBits bits
  let mag : Nat := if eb == 0 then fb else (2 ^ 23) + fb
  let exp2 : Int := if eb == 0 then -149 else (eb : Int) - 150
  let mant : Int := if f32Sign bits then -(mag : Int) else (mag : Int)
  (mant, exp2)

/-- Finiteness-checked binary32 decoder returning `none` on `±Inf` and `NaN`. -/
def decodeF32? (bits : UInt32) : Option (Int × Int) :=
  if f32IsFinite bits then some (decodeF32 bits) else none

/-- Exact boundary-bridge proposition for a single `f32` bit pattern aligned to `2^eBase`. -/
def F32Aligned (eBase : Int) (bits : UInt32) (scaledVal : Int) : Prop :=
  DyadicAligned (f32IsFinite bits) (decodeF32 bits) eBase scaledVal

/-- Executable checker for `F32Aligned`. -/
def f32AlignedCheck (eBase : Int) (bits : UInt32) (scaledVal : Int) : Bool :=
  dyadicAlignedCheck (f32IsFinite bits) (decodeF32 bits) eBase scaledVal

theorem f32Aligned_sound (eBase : Int) (bits : UInt32) (scaledVal : Int)
    (h : f32AlignedCheck eBase bits scaledVal = true) :
    F32Aligned eBase bits scaledVal :=
  dyadicAligned_sound (f32IsFinite bits) (decodeF32 bits) eBase scaledVal h

/-- Boundary bridge proposition for a vector of `n` binary32 bit patterns. -/
def F32VecBridge (n : Nat) (eBase : Int) (rawBits : List UInt32) (scaledVec : List Int) : Prop :=
  rawBits.length = n ∧ scaledVec.length = n ∧
  ∀ i, i < n → F32Aligned eBase (rawBits.getD i 0) (vecGet scaledVec i)

/-- Total arithmetic decoding equation for `decodeF32` directly from `bits.toNat`,
    covering subnormal (`eb = 0`, `exp2 = -149`) and normal (`eb ≠ 0`, implicit leading bit `2^23`,
    bias `127 + 23 = 150`) branches (for finite-guarded ISO/IEC 60559 semantics see `decodeF32?_spec`). -/
theorem decodeF32_spec (bits : UInt32) :
    let u : Nat := bits.toNat
    let s : Nat := u / 2 ^ 31
    let eb : Nat := (u / 2 ^ 23) % 256
    let fb : Nat := u % 2 ^ 23
    let mag : Nat := if eb = 0 then fb else 2 ^ 23 + fb
    let exp2 : Int := if eb = 0 then -149 else (eb : Int) - 150
    decodeF32 bits = (if s = 1 then -(mag : Int) else (mag : Int), exp2) := by
  rcases f32_bit_decomposition bits with ⟨hs, he, hf, _⟩
  unfold decodeF32
  dsimp only
  rw [hs, he, hf]
  by_cases h1 : bits.toNat / 2 ^ 31 = 1 <;> by_cases h0 : (bits.toNat / 2 ^ 23) % 256 = 0 <;>
    simp only [h1, h0, decide_true, decide_false, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]

/-- Finiteness-guarded ISO/IEC 60559 decoding specification for `decodeF32?`:
    returns `none` iff biased exponent `eb = 255` (`±Inf`/`NaN`), and `some (mant, exp2)`
    matching exact subnormal/normal binary32 arithmetic otherwise. -/
theorem decodeF32?_spec (bits : UInt32) :
    let u : Nat := bits.toNat
    let s : Nat := u / 2 ^ 31
    let eb : Nat := (u / 2 ^ 23) % 256
    let fb : Nat := u % 2 ^ 23
    let mag : Nat := if eb = 0 then fb else 2 ^ 23 + fb
    let exp2 : Int := if eb = 0 then -149 else (eb : Int) - 150
    decodeF32? bits =
      if eb < 255 then some (if s = 1 then -(mag : Int) else (mag : Int), exp2) else none := by
  unfold decodeF32? f32IsFinite
  rcases f32_bit_decomposition bits with ⟨_, he, _, _⟩
  have hdec := decodeF32_spec bits
  dsimp only at hdec ⊢
  rw [he, hdec]
  by_cases hfin : (bits.toNat / 2 ^ 23) % 256 < 255 <;>
    simp only [hfin, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Executable O(n) structural-traversal checker for `F32VecBridge`. -/
def f32VecBridgeCheck (n : Nat) (eBase : Int) (rawBits : List UInt32) (scaledVec : List Int) : Bool :=
  bridgeVecSteps (f32AlignedCheck eBase) n rawBits scaledVec

theorem f32VecBridge_sound (n : Nat) (eBase : Int)
    (rawBits : List UInt32) (scaledVec : List Int)
    (h : f32VecBridgeCheck n eBase rawBits scaledVec = true) :
    F32VecBridge n eBase rawBits scaledVec :=
  bridgeVecSteps_sound 0 (f32AlignedCheck eBase) (F32Aligned eBase)
    (f32Aligned_sound eBase) n rawBits scaledVec h

/-- Boundary bridge proposition for an `m × n` matrix of binary32 bit patterns. -/
def F32MatBridge (m n : Nat) (eBase : Int)
    (rawBits : List (List UInt32)) (scaledMat : List (List Int)) : Prop :=
  rawBits.length = m ∧ scaledMat.length = m ∧
  ∀ i, i < m → F32VecBridge n eBase (rawBits.getD i []) (scaledMat.getD i [])

/-- Executable O(m + m·n) structural-traversal checker for `F32MatBridge`. -/
def f32MatBridgeCheck (m n : Nat) (eBase : Int)
    (rawBits : List (List UInt32)) (scaledMat : List (List Int)) : Bool :=
  bridgeMatSteps (f32AlignedCheck eBase) m n rawBits scaledMat

theorem f32MatBridge_sound (m n : Nat) (eBase : Int)
    (rawBits : List (List UInt32)) (scaledMat : List (List Int))
    (h : f32MatBridgeCheck m n eBase rawBits scaledMat = true) :
    F32MatBridge m n eBase rawBits scaledMat :=
  bridgeMatSteps_sound 0 (f32AlignedCheck eBase) (F32Aligned eBase)
    (f32Aligned_sound eBase) m n rawBits scaledMat h

end WorldFold.Ieee754
