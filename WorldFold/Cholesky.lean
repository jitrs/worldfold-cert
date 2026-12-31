import WorldFold.Basic

/-!
  `WorldFold.Cholesky` — Soundness theorems for Cholesky & `LDLᵀ`
  SPD factorization.

  Proves lower-triangularity, positive diagonal, entrywise max-norm residual bounds
  `‖L Lᵀ - A · scale‖_max ≤ tol`, and genuine algebraic **Positive Definiteness**:
  `∀ x ≠ 0, xᵀ (L Lᵀ) x > 0` over `Int` (and PSD `xᵀ (L Lᵀ) x ≥ 0` reused by `QpKkt`).

  Contract boundary warning:
  - When `tol > 0`, `CholeskySpdSpec` certifies `L Lᵀ ≻ 0` and entrywise proximity to `A · scale`,
    NOT that `A` itself is positive definite (e.g. `A = [[-1]], L = [[1]], tol = 2` passes).
  - For strict positive definiteness of the INPUT matrix `A` itself (`∀ x ≠ 0, xᵀ A x > 0`),
    use `tol = 0` (`cholesky_exact_A_pd`) or exact `LDLᵀ` (`LdlExactPdSpec` / `ldl_exact_pd_sound`).
-/

namespace WorldFold.Cholesky

/-- Entry `(i, j)` of `L Lᵀ` for an `n × n` matrix `L`. -/
def lltEntry (n : Nat) (L : List (List Int)) (i j : Nat) : Int :=
  rangeSum n (fun p => matGet L i p * matGet L j p)

/-- Quadratic form `xᵀ (L Lᵀ) x`. -/
def quadFormLLT (n : Nat) (L : List (List Int)) (x : Nat → Int) : Int :=
  rangeSum n (fun i => rangeSum n (fun j => x i * lltEntry n L i j * x j))

/-- Lower-triangular condition (`L[i, j] = 0` for `i < j < n`). -/
def IsLowerTriangular (n : Nat) (L : List (List Int)) : Prop :=
  ∀ i j, i < n → j < n → i < j → matGet L i j = 0

/-- Strictly positive diagonal (`L[i, i] > 0` for `i < n`). -/
def HasPosDiag (n : Nat) (L : List (List Int)) : Prop :=
  ∀ i, i < n → 0 < matGet L i i

/-- Entrywise residual bound `| (L Lᵀ)[i, j] - A[i, j] * scale | ≤ tol`. -/
def ResidualBound (n : Nat) (A L : List (List Int)) (scale : Int) (tol : Nat) : Prop :=
  ∀ i j, i < n → j < n →
    -(tol : Int) ≤ lltEntry n L i j - matGet A i j * scale ∧
    lltEntry n L i j - matGet A i j * scale ≤ (tol : Int)

/-- Genuine Positive Definiteness of `L Lᵀ` over `Int`: `x ≠ 0 → xᵀ (L Lᵀ) x > 0`. -/
def IsPositiveDefiniteLLT (n : Nat) (L : List (List Int)) : Prop :=
  ∀ x : Nat → Int, (∃ i, i < n ∧ x i ≠ 0) → 0 < quadFormLLT n L x

/-- Full Cholesky SPD specification (`Prop`). -/
def CholeskySpdSpec (n : Nat) (A L : List (List Int)) (scale : Int) (tol : Nat) : Prop :=
  0 < scale ∧
  IsLowerTriangular n L ∧
  HasPosDiag n L ∧
  ResidualBound n A L scale tol ∧
  IsPositiveDefiniteLLT n L

/-- Quadratic form `xᵀ A x` on the input matrix `A`. -/
abbrev quadFormA (n : Nat) (A : List (List Int)) (x : Nat → Int) : Int :=
  quadForm n A x

/-- Structural O(min(i,j)) lower-triangular dot product `∑_{p=0}^{min(i,j)} L[i,p] * L[j,p]`
    via `dotPrefix` (reduces `choleskySpdCheck` from O(n⁴) to O(n³) kernel steps). -/
private def lltEntryTri (L : List (List Int)) (i j : Nat) : Int :=
  dotPrefix (min i j + 1) (L.getD i []) (L.getD j [])

/-- Executable boolean checker for Cholesky SPD witness `L` (checks exact `n × n` shapes,
    symmetry of `A`, and lower-triangular residual `j ≤ i` using `lltEntryTri`; structural
    traversal complexity `O(n³)`). -/
def choleskySpdCheck (n : Nat) (A L : List (List Int)) (scale : Int) (tol : Nat) : Bool :=
  matShapeCheck A n n &&
  matShapeCheck L n n &&
  decide (0 < scale) &&
  rangeAll n (fun i =>
    decide (0 < matGet L i i) &&
    rangeAll n (fun j => !(decide (i < j)) || decide (matGet L i j = 0))) &&
  rangeAll n (fun i =>
    rangeAll (i + 1) (fun j =>
      decide (matGet A i j = matGet A j i) &&
      absDiffLe (lltEntryTri L i j) (matGet A i j * scale) tol))

/-- Algebraic identity: `xᵀ (L Lᵀ) x = ∑_{p < n} (Lᵀ x)_p²`. -/
theorem quadFormLLT_eq_sum_sq (n : Nat) (L : List (List Int)) (x : Nat → Int) :
    quadFormLLT n L x =
      rangeSum n (fun p =>
        rangeSum n (fun i => matGet L i p * x i) *
        rangeSum n (fun j => matGet L j p * x j)) := by
  unfold quadFormLLT lltEntry
  have h1 :
      rangeSum n (fun i => rangeSum n (fun j => x i * rangeSum n (fun p => matGet L i p * matGet L j p) * x j)) =
      rangeSum n (fun i => rangeSum n (fun j => rangeSum n (fun p => (matGet L i p * x i) * (matGet L j p * x j)))) := by
    apply rangeSum_congr; intro i _
    apply rangeSum_congr; intro j _
    rw [← rangeSum_mul_left, ← rangeSum_mul_right]
    apply rangeSum_congr; intro p _
    calc
      x i * (matGet L i p * matGet L j p) * x j
          = (x i * matGet L i p) * (matGet L j p * x j) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      _ = (matGet L i p * x i) * (matGet L j p * x j) := by
              rw [Int.mul_comm (x i) (matGet L i p)]
  rw [h1]
  have h2 :
      rangeSum n (fun i => rangeSum n (fun j => rangeSum n (fun p => (matGet L i p * x i) * (matGet L j p * x j)))) =
      rangeSum n (fun i => rangeSum n (fun p => rangeSum n (fun j => (matGet L i p * x i) * (matGet L j p * x j)))) := by
    apply rangeSum_congr; intro i _
    exact rangeSum_swap n n (fun j p => (matGet L i p * x i) * (matGet L j p * x j))
  rw [h2, rangeSum_swap n n]
  apply rangeSum_congr; intro p _
  rw [← rangeSum_mul_right]
  apply rangeSum_congr; intro i _
  rw [rangeSum_mul_left]

/-- Every matrix of the form `L Lᵀ` is automatically positive semidefinite over `Int`. -/
theorem quadFormLLT_nonneg (n : Nat) (L : List (List Int)) (x : Nat → Int) :
    0 ≤ quadFormLLT n L x := by
  rw [quadFormLLT_eq_sum_sq]
  apply rangeSum_nonneg
  intro p _
  exact int_sq_nonneg (rangeSum n (fun i => matGet L i p * x i))

/-- Lower-triangular `L` with strictly positive diagonal implies `L Lᵀ` is strictly positive definite. -/
theorem llt_positive_definite (n : Nat) (L : List (List Int))
    (hlt : IsLowerTriangular n L) (hdiag : HasPosDiag n L) :
    IsPositiveDefiniteLLT n L := by
  intro x hne
  rw [quadFormLLT_eq_sum_sq]
  rcases exists_max_nonzero n x hne with ⟨m, hm, hxm, hmax⟩
  apply rangeSum_pos_of_nonneg_and_exists_pos
  · intro p _
    exact int_sq_nonneg (rangeSum n (fun i => matGet L i p * x i))
  · refine ⟨m, hm, ?_⟩
    have hsingle : rangeSum n (fun i => matGet L i m * x i) = matGet L m m * x m := by
      apply rangeSum_single n m _ hm
      intro i hi him
      rcases Nat.lt_or_gt_of_ne him with hilt | higt
      · rw [hlt i m hi hm hilt, Int.zero_mul]
      · rw [hmax i higt hi, Int.mul_zero]
    rw [hsingle]
    have hprod_ne : matGet L m m * x m ≠ 0 := by
      intro h0
      have hd : matGet L m m ≠ 0 := Int.ne_of_gt (hdiag m hm)
      rcases Int.mul_eq_zero.mp h0 with hL | hx
      · exact hd hL
      · exact hxm hx
    exact int_sq_pos_of_ne_zero hprod_ne

private theorem rangeSum_trunc_zero : ∀ (n m : Nat) (f : Nat → Int),
    m ≤ n → (∀ p, m ≤ p → p < n → f p = 0) → rangeSum n f = rangeSum m f := by
  intro n
  induction n with
  | zero =>
    intro m f hm _
    have : m = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro m f hm hz
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hmle : m ≤ k := by omega
      simp only [rangeSum]
      have hfk : f k = 0 := hz k hmle (Nat.lt_succ_self k)
      rw [ih m f hmle (fun p hpm hpk => hz p hpm (Nat.lt_succ_of_lt hpk)), hfk]
      omega

private theorem lltEntry_eq_tri (n : Nat) (L : List (List Int)) (hlt : IsLowerTriangular n L)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    lltEntry n L i j = lltEntryTri L i j := by
  unfold lltEntry lltEntryTri
  rw [dotPrefix_eq_rangeSum]
  apply rangeSum_trunc_zero n (min i j + 1) _ (by omega)
  intro p hp hpn
  by_cases hij : i ≤ j
  · have hip : i < p := by omega
    rw [hlt i p hi hpn hip, Int.zero_mul]
  · have hjp : j < p := by omega
    rw [hlt j p hj hpn hjp, Int.mul_zero]

private theorem lltEntryTri_symm (L : List (List Int)) (i j : Nat) :
    lltEntryTri L i j = lltEntryTri L j i := by
  unfold lltEntryTri
  have hmin : min i j = min j i := by omega
  rw [hmin, dotPrefix_eq_rangeSum, dotPrefix_eq_rangeSum]
  apply rangeSum_congr; intro p _
  exact Int.mul_comm _ _

/-- Soundness Theorem for Cholesky SPD factorization. -/
theorem cholesky_spd_sound (n : Nat) (A L : List (List Int)) (scale : Int) (tol : Nat)
    (h : choleskySpdCheck n A L scale tol = true) :
    CholeskySpdSpec n A L scale tol := by
  unfold choleskySpdCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hscale : 0 < scale := of_decide_eq_true h.1.1.2
  have hdiag : HasPosDiag n L := by
    intro i hi
    have h1 := rangeAll_sound n _ h.1.2 i hi
    rw [Bool.and_eq_true] at h1
    exact of_decide_eq_true h1.1
  have hlt : IsLowerTriangular n L := by
    intro i j hi hj hij
    have h1 := rangeAll_sound n _ h.1.2 i hi
    rw [Bool.and_eq_true] at h1
    have h2 := rangeAll_sound n _ h1.2 j hj
    rw [Bool.or_eq_true] at h2
    rcases h2 with hnot | heq
    · have : decide (i < j) = true := decide_eq_true hij
      rw [this] at hnot
      exact Bool.noConfusion hnot
    · exact of_decide_eq_true heq
  have hres : ResidualBound n A L scale tol := by
    intro i j hi hj
    rw [lltEntry_eq_tri n L hlt i j hi hj]
    by_cases hji : j ≤ i
    · have h1 := rangeAll_sound n _ h.2 i hi
      have h2 := rangeAll_sound (i + 1) _ h1 j (by omega)
      rw [Bool.and_eq_true] at h2
      exact absDiffLe_sound h2.2
    · have hij : i ≤ j := by omega
      have h1 := rangeAll_sound n _ h.2 j hj
      have h2 := rangeAll_sound (j + 1) _ h1 i (by omega)
      rw [Bool.and_eq_true] at h2
      have hsym : matGet A j i = matGet A i j := of_decide_eq_true h2.1
      rw [lltEntryTri_symm L i j, ← hsym]
      exact absDiffLe_sound h2.2
  exact ⟨hscale, hlt, hdiag, hres, llt_positive_definite n L hlt hdiag⟩

/-- Exact Positive Definiteness of the INPUT matrix `A` itself when `tol = 0` and `scale > 0`:
    `∀ x ≠ 0, 0 < xᵀ A x`. -/
theorem cholesky_exact_A_pd (n : Nat) (A L : List (List Int)) (scale : Int)
    (hspec : CholeskySpdSpec n A L scale 0) :
    ∀ x : Nat → Int, (∃ i, i < n ∧ x i ≠ 0) → 0 < quadFormA n A x := by
  rcases hspec with ⟨hscale, _, _, hres, hpd⟩
  intro x hx
  have hpos : 0 < quadFormLLT n L x := hpd x hx
  have heq : quadFormLLT n L x = scale * quadFormA n A x := by
    unfold quadFormLLT quadFormA quadForm
    rw [← rangeSum_mul_left]
    apply rangeSum_congr; intro i hi
    rw [← rangeSum_mul_left]
    apply rangeSum_congr; intro j hj
    have hr := hres i j hi hj
    have hentry : lltEntry n L i j = matGet A i j * scale := by omega
    rw [hentry]
    calc
      x i * (matGet A i j * scale) * x j
          = (x i * matGet A i j) * (scale * x j) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      _ = (x i * matGet A i j) * (x j * scale) := by
              rw [Int.mul_comm scale (x j)]
      _ = scale * (x i * matGet A i j * x j) := by
              rw [← Int.mul_assoc, Int.mul_comm _ scale]
  rw [heq] at hpos
  by_cases hA : 0 < quadFormA n A x
  · exact hA
  · have hnp : scale * quadFormA n A x ≤ 0 := by
      have h1 : 0 ≤ scale * (-quadFormA n A x) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at h1
      omega
    omega

/-- Exact Cholesky (`tol = 0`, `scale > 0`) implies `A` itself is symmetric on `[0, n) × [0, n)`. -/
theorem cholesky_exact_A_symm (n : Nat) (A L : List (List Int)) (scale : Int)
    (hspec : CholeskySpdSpec n A L scale 0) :
    ∀ i j, i < n → j < n → matGet A i j = matGet A j i := by
  rcases hspec with ⟨hscale, _, _, hres, _⟩
  intro i j hi hj
  have h1 := hres i j hi hj
  have h2 := hres j i hj hi
  have hsym : lltEntry n L i j = lltEntry n L j i := by
    unfold lltEntry; apply rangeSum_congr; intro p _; exact Int.mul_comm _ _
  have hmul : matGet A i j * scale = matGet A j i * scale := by omega
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hscale) hmul

/-! ### Exact Rational `LDLᵀ` Positive Definiteness (Zero Square Roots — Covers 100% of Rational SPD Matrices) -/

/-- Structural O(k) traversal three-way weighted dot product `∑_{p < k} a[p] * d[p] * b[p]`
    (reduces `ldlExactPdCheck` from O(n⁴) to O(n³) kernel steps). -/
private def weightedDotPrefix : Nat → List Int → List Int → List Int → Int
  | 0, _, _, _ => 0
  | k + 1, a, d, b =>
    a.headD 0 * d.headD 0 * b.headD 0 + weightedDotPrefix k a.tail d.tail b.tail

private theorem weightedDotPrefix_eq_rangeSum : ∀ (k : Nat) (a d b : List Int),
    weightedDotPrefix k a d b = rangeSum k (fun p => vecGet a p * vecGet d p * vecGet b p)
  | 0, _, _, _ => rfl
  | k + 1, a, d, b => by
    rw [rangeSum_succ_head]
    unfold weightedDotPrefix
    rw [vecGet_headD a, vecGet_headD d, vecGet_headD b, weightedDotPrefix_eq_rangeSum k a.tail d.tail b.tail]
    congr 1
    apply rangeSum_congr; intro p _
    rw [vecGet_tail a p, vecGet_tail d p, vecGet_tail b p]

/-- Entry `(i, j)` of `L D Lᵀ` using truncated lower-triangular sum `p ≤ min(i, j)`. -/
def ldlEntry (L : List (List Int)) (D : List Int) (i j : Nat) : Int :=
  rangeSum (min i j + 1) (fun p => matGet L i p * vecGet D p * matGet L j p)

/-- Structural O(min(i, j)) entry `(i, j)` of `L D Lᵀ` via `weightedDotPrefix`. -/
private def ldlEntryTri (L : List (List Int)) (D : List Int) (i j : Nat) : Int :=
  weightedDotPrefix (min i j + 1) (L.getD i []) D (L.getD j [])

private theorem ldlEntryTri_eq_ldlEntry (L : List (List Int)) (D : List Int) (i j : Nat) :
    ldlEntryTri L D i j = ldlEntry L D i j :=
  weightedDotPrefix_eq_rangeSum (min i j + 1) (L.getD i []) D (L.getD j [])

/-- Full entry `(i, j)` of `L D Lᵀ` summed over `0 .. n - 1`. -/
private def ldlEntryFull (n : Nat) (L : List (List Int)) (D : List Int) (i j : Nat) : Int :=
  rangeSum n (fun p => matGet L i p * vecGet D p * matGet L j p)

/-- Exact `L D Lᵀ = A · scale` Positive Definiteness specification (`Prop`):
    proves the INPUT matrix `A` ITSELF is strictly positive definite (`∀ x ≠ 0, xᵀ A x > 0`,
    and homogeneously over `ℚⁿ`) without requiring integer square roots. -/
def LdlExactPdSpec (n : Nat) (A L : List (List Int)) (D : List Int) (scale : Int) : Prop :=
  0 < scale ∧
  IsLowerTriangular n L ∧
  HasPosDiag n L ∧
  (∀ p, p < n → 0 < vecGet D p) ∧
  (∀ i j, i < n → j < n → ldlEntry L D i j = matGet A i j * scale) ∧
  (∀ x : Nat → Int, (∃ i, i < n ∧ x i ≠ 0) → 0 < quadFormA n A x)

/-- Executable O(n³) structural-traversal checker for exact `L D Lᵀ = A · scale` SPD witness `(L, D)`
    with exact input shape checks (rejects silent zero-padding). -/
def ldlExactPdCheck (n : Nat) (A L : List (List Int)) (D : List Int) (scale : Int) : Bool :=
  matShapeCheck A n n &&
  matShapeCheck L n n &&
  vecShapeCheck D n &&
  decide (0 < scale) &&
  rangeAll n (fun i =>
    decide (0 < matGet L i i) &&
    decide (0 < vecGet D i) &&
    rangeAll n (fun j => !(decide (i < j)) || decide (matGet L i j = 0))) &&
  rangeAll n (fun i =>
    rangeAll (i + 1) (fun j =>
      decide (matGet A i j = matGet A j i) &&
      decide (ldlEntryTri L D i j = matGet A i j * scale)))

private theorem ldlEntryFull_eq_ldlEntry (n : Nat) (L : List (List Int)) (D : List Int)
    (hlt : IsLowerTriangular n L) (i j : Nat) (hi : i < n) (hj : j < n) :
    ldlEntryFull n L D i j = ldlEntry L D i j := by
  unfold ldlEntryFull ldlEntry
  apply rangeSum_trunc_zero n (min i j + 1) _ (by omega)
  intro p hp hpn
  by_cases hij : i ≤ j
  · have hip : i < p := by omega
    rw [hlt i p hi hpn hip, Int.zero_mul, Int.zero_mul]
  · have hjp : j < p := by omega
    rw [hlt j p hj hpn hjp, Int.mul_zero]

private theorem ldlEntry_symm (L : List (List Int)) (D : List Int) (i j : Nat) :
    ldlEntry L D i j = ldlEntry L D j i := by
  unfold ldlEntry
  have hmin : min i j = min j i := by omega
  rw [hmin]
  apply rangeSum_congr; intro p _
  rw [Int.mul_assoc, Int.mul_comm (vecGet D p) (matGet L j p), ← Int.mul_assoc,
      Int.mul_comm (matGet L i p) (matGet L j p), Int.mul_assoc,
      Int.mul_comm (matGet L i p) (vecGet D p), ← Int.mul_assoc]

/-- Soundness Theorem: exact `L D Lᵀ = A · scale` proves `∀ x ≠ 0, xᵀ A x > 0`. -/
theorem ldl_exact_pd_sound (n : Nat) (A L : List (List Int)) (D : List Int) (scale : Int)
    (h : ldlExactPdCheck n A L D scale = true) :
    LdlExactPdSpec n A L D scale := by
  unfold ldlExactPdCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hscale : 0 < scale := of_decide_eq_true h.1.1.2
  have hdiag : HasPosDiag n L := fun i hi => by
    have h1 := rangeAll_sound n _ h.1.2 i hi
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    exact of_decide_eq_true h1.1.1
  have hDpos : ∀ p, p < n → 0 < vecGet D p := fun p hp => by
    have h1 := rangeAll_sound n _ h.1.2 p hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    exact of_decide_eq_true h1.1.2
  have hlt : IsLowerTriangular n L := fun i j hi hj hij => by
    have h1 := rangeAll_sound n _ h.1.2 i hi
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    have h2 := rangeAll_sound n _ h1.2 j hj
    rw [Bool.or_eq_true] at h2
    rcases h2 with hnot | heq
    · have : decide (i < j) = true := decide_eq_true hij
      rw [this] at hnot; exact Bool.noConfusion hnot
    · exact of_decide_eq_true heq
  have heq_entry : ∀ i j, i < n → j < n → ldlEntry L D i j = matGet A i j * scale := by
    intro i j hi hj
    by_cases hji : j ≤ i
    · have h1 := rangeAll_sound n _ h.2 i hi
      have h2 := rangeAll_sound (i + 1) _ h1 j (by omega)
      rw [Bool.and_eq_true] at h2
      rw [← ldlEntryTri_eq_ldlEntry]
      exact of_decide_eq_true h2.2
    · have h1 := rangeAll_sound n _ h.2 j hj
      have h2 := rangeAll_sound (j + 1) _ h1 i (by omega)
      rw [Bool.and_eq_true] at h2
      have hsym : matGet A j i = matGet A i j := of_decide_eq_true h2.1
      rw [ldlEntry_symm L D i j, ← ldlEntryTri_eq_ldlEntry, ← hsym]
      exact of_decide_eq_true h2.2
  refine ⟨hscale, hlt, hdiag, hDpos, heq_entry, ?_⟩
  intro x hx
  -- Express `scale * quadFormA n A x = ∑_{p < n} D[p] * (Lᵀ x)_p²`
  have hquad_eq :
      scale * quadFormA n A x =
      rangeSum n (fun p =>
        vecGet D p *
        (rangeSum n (fun i => matGet L i p * x i) *
         rangeSum n (fun j => matGet L j p * x j))) := by
    have h1 :
        scale * quadFormA n A x =
        rangeSum n (fun i => rangeSum n (fun j => x i * ldlEntryFull n L D i j * x j)) := by
      unfold quadFormA quadForm
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro i hi
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro j hj
      rw [ldlEntryFull_eq_ldlEntry n L D hlt i j hi hj, heq_entry i j hi hj]
      calc
        scale * (x i * matGet A i j * x j)
            = (x i * matGet A i j) * (x j * scale) := by
                rw [Int.mul_comm scale, Int.mul_assoc]
        _ = (x i * matGet A i j) * (scale * x j) := by
                rw [Int.mul_comm (x j) scale]
        _ = x i * (matGet A i j * scale) * x j := by
                rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [h1]
    unfold ldlEntryFull
    have h2 :
        rangeSum n (fun i => rangeSum n (fun j =>
          x i * rangeSum n (fun p => matGet L i p * vecGet D p * matGet L j p) * x j)) =
        rangeSum n (fun i => rangeSum n (fun j => rangeSum n (fun p =>
          vecGet D p * ((matGet L i p * x i) * (matGet L j p * x j))))) := by
      apply rangeSum_congr; intro i _
      apply rangeSum_congr; intro j _
      rw [← rangeSum_mul_left, ← rangeSum_mul_right]
      apply rangeSum_congr; intro p _
      calc
        x i * (matGet L i p * vecGet D p * matGet L j p) * x j
            = (x i * matGet L i p) * (vecGet D p * (matGet L j p * x j)) := by
                rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        _ = (matGet L i p * x i) * (vecGet D p * (matGet L j p * x j)) := by
                rw [Int.mul_comm (x i) (matGet L i p)]
        _ = vecGet D p * ((matGet L i p * x i) * (matGet L j p * x j)) := by
                rw [Int.mul_left_comm]
    rw [h2]
    have hswap1 :
        rangeSum n (fun i => rangeSum n (fun j => rangeSum n (fun p =>
          vecGet D p * ((matGet L i p * x i) * (matGet L j p * x j))))) =
        rangeSum n (fun i => rangeSum n (fun p => rangeSum n (fun j =>
          vecGet D p * ((matGet L i p * x i) * (matGet L j p * x j))))) := by
      apply rangeSum_congr; intro i _
      exact rangeSum_swap n n _
    rw [hswap1, rangeSum_swap n n]
    apply rangeSum_congr; intro p _
    have hpullD :
        rangeSum n (fun i => rangeSum n (fun j =>
          vecGet D p * ((matGet L i p * x i) * (matGet L j p * x j)))) =
        vecGet D p * rangeSum n (fun i => rangeSum n (fun j =>
          (matGet L i p * x i) * (matGet L j p * x j))) := by
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro i _
      rw [← rangeSum_mul_left]
    rw [hpullD]
    congr 1
    rw [← rangeSum_mul_right]
    apply rangeSum_congr; intro i _
    rw [← rangeSum_mul_left]
  -- By `exists_max_nonzero`, pick largest index `m` with `x m ≠ 0`
  rcases exists_max_nonzero n x hx with ⟨m, hm, hxm, hmax⟩
  have hpos_sum :
      0 < rangeSum n (fun p =>
        vecGet D p *
        (rangeSum n (fun i => matGet L i p * x i) *
         rangeSum n (fun j => matGet L j p * x j))) := by
    apply rangeSum_pos_of_nonneg_and_exists_pos
    · intro p hp
      exact Int.mul_nonneg (by have := hDpos p hp; omega) (int_sq_nonneg _)
    · refine ⟨m, hm, ?_⟩
      have hcol : rangeSum n (fun i => matGet L i m * x i) = matGet L m m * x m := by
        apply rangeSum_single n m _ hm
        intro i hi hne
        by_cases him : i < m
        · rw [hlt i m hi hm him, Int.zero_mul]
        · have hmi : m < i := by omega
          rw [hmax i hmi hi, Int.mul_zero]
      rw [hcol]
      have hprod_ne : matGet L m m * x m ≠ 0 := by
        intro h0
        have hd : matGet L m m ≠ 0 := Int.ne_of_gt (hdiag m hm)
        rcases Int.mul_eq_zero.mp h0 with hL | hx0
        · exact hd hL
        · exact hxm hx0
      exact Int.mul_pos (hDpos m hm) (int_sq_pos_of_ne_zero hprod_ne)
  rw [← hquad_eq] at hpos_sum
  by_cases hA : 0 < quadFormA n A x
  · exact hA
  · have hnp : scale * quadFormA n A x ≤ 0 := by
      have h1 : 0 ≤ scale * (-quadFormA n A x) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at h1
      omega
    omega

/-- Exact `LDLᵀ` factorization implies `A` itself is symmetric on `[0, n) × [0, n)`. -/
theorem ldl_exact_A_symm (n : Nat) (A L : List (List Int)) (D : List Int) (scale : Int)
    (hspec : LdlExactPdSpec n A L D scale) :
    ∀ i j, i < n → j < n → matGet A i j = matGet A j i := by
  rcases hspec with ⟨hscale, _, _, _, heq, _⟩
  intro i j hi hj
  have h1 := heq i j hi hj
  have h2 := heq j i hj hi
  have hmul : matGet A i j * scale = matGet A j i * scale := by
    rw [← h1, ldlEntry_symm, h2]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hscale) hmul

end WorldFold.Cholesky
