/-!
  `WorldFold.Basic` — Foundational primitives and algebraic sum lemmas
  shared across `WorldFold` specifications (`Init`/`Std` only, zero Mathlib).
-/

namespace WorldFold

/-- Specification version identifier checked by certificates. -/
def specVersion : String := "worldfold-v1"

/-- Row-major integer matrix entry lookup with default `0`. -/
def matGet (m : List (List Int)) (i j : Nat) : Int :=
  (m.getD i []).getD j 0

/-- Row-major boolean adjacency matrix entry lookup with default `false`. -/
def matBGet (m : List (List Bool)) (i j : Nat) : Bool :=
  (m.getD i []).getD j false

/-- Integer vector entry lookup with default `0`. -/
def vecGet (v : List Int) (i : Nat) : Int :=
  v.getD i 0

theorem vecGet_headD (v : List Int) : v.headD 0 = vecGet v 0 := by
  cases v <;> rfl

theorem vecGet_tail (v : List Int) (i : Nat) : vecGet v.tail i = vecGet v (i + 1) := by
  cases v <;> simp [vecGet]

theorem vecGet_map_mul (D : Int) : ∀ (l : List Int) (i : Nat),
    vecGet (l.map (fun v => D * v)) i = D * vecGet l i
  | [], _ => by simp [vecGet]
  | _ :: _, 0 => by simp [vecGet]
  | _ :: rest, i + 1 => by
    simp only [List.map_cons, vecGet, List.getD_cons_succ]
    exact vecGet_map_mul D rest i

/-- Nat vector entry lookup with default `0`. -/
def natGet (v : List Nat) (i : Nat) : Nat :=
  v.getD i 0

/-- Bool vector entry lookup with default `false`. -/
def boolGet (v : List Bool) (i : Nat) : Bool :=
  v.getD i false

/-- Exact integer residual bound `|a - b| ≤ tol`. -/
def absDiffLe (a b : Int) (tol : Nat) : Bool :=
  decide (-(tol : Int) ≤ a - b) && decide (a - b ≤ (tol : Int))

theorem absDiffLe_sound {a b : Int} {tol : Nat}
    (h : absDiffLe a b tol = true) :
    -(tol : Int) ≤ a - b ∧ a - b ≤ (tol : Int) := by
  unfold absDiffLe at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

/-- Universal bounded quantifier over `0 .. n - 1`. -/
def rangeAll : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && rangeAll k p

theorem rangeAll_sound : ∀ (n : Nat) (p : Nat → Bool),
    rangeAll n p = true → ∀ i, i < n → p i = true
  | 0, _, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, p, h, i, hi => by
    unfold rangeAll at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact rangeAll_sound k p h.2 i hlt
    · rw [heq]; exact h.1

/-- Existential bounded quantifier over `0 .. n - 1`. -/
def rangeAny : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || rangeAny k p

theorem rangeAny_sound : ∀ (n : Nat) (p : Nat → Bool),
    rangeAny n p = true → ∃ i, i < n ∧ p i = true
  | 0, _, h => Bool.noConfusion h
  | k + 1, p, h => by
    unfold rangeAny at h
    rw [Bool.or_eq_true] at h
    rcases h with hk | hrest
    · exact ⟨k, Nat.lt_succ_self k, hk⟩
    · rcases rangeAny_sound k p hrest with ⟨i, hi, hpi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

/-- Exact finite sum `∑_{i = 0}^{n - 1} f i` over `Int`. -/
def rangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => rangeSum k f + f k

theorem rangeSum_congr : ∀ (n : Nat) (f g : Nat → Int),
    (∀ i, i < n → f i = g i) → rangeSum n f = rangeSum n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    unfold rangeSum
    rw [rangeSum_congr k f g (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k)]

theorem rangeSum_zero : ∀ (n : Nat) (f : Nat → Int),
    (∀ i, i < n → f i = 0) → rangeSum n f = 0
  | 0, _, _ => rfl
  | k + 1, f, h => by
    unfold rangeSum
    rw [rangeSum_zero k f (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k)]
    omega

theorem rangeSum_add : ∀ (n : Nat) (f g : Nat → Int),
    rangeSum n (fun i => f i + g i) = rangeSum n f + rangeSum n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [rangeSum]
    rw [rangeSum_add k f g]
    omega

theorem rangeSum_sub : ∀ (n : Nat) (f g : Nat → Int),
    rangeSum n (fun i => f i - g i) = rangeSum n f - rangeSum n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [rangeSum]
    rw [rangeSum_sub k f g]
    omega

theorem rangeSum_mul_left : ∀ (n : Nat) (c : Int) (f : Nat → Int),
    rangeSum n (fun i => c * f i) = c * rangeSum n f
  | 0, c, _ => by simp [rangeSum]
  | k + 1, c, f => by
    unfold rangeSum
    rw [rangeSum_mul_left k c f, Int.mul_add]

theorem rangeSum_mul_right : ∀ (n : Nat) (f : Nat → Int) (c : Int),
    rangeSum n (fun i => f i * c) = rangeSum n f * c
  | 0, _, c => by simp [rangeSum]
  | k + 1, f, c => by
    unfold rangeSum
    rw [rangeSum_mul_right k f c, Int.add_mul]

theorem rangeSum_swap : ∀ (m n : Nat) (f : Nat → Nat → Int),
    rangeSum m (fun i => rangeSum n (fun j => f i j)) =
      rangeSum n (fun j => rangeSum m (fun i => f i j))
  | 0, n, f => by
    simp only [rangeSum]
    exact (rangeSum_zero n _ (fun _ _ => rfl)).symm
  | m + 1, n, f => by
    simp only [rangeSum]
    rw [rangeSum_swap m n f, ← rangeSum_add]

theorem rangeSum_nonneg : ∀ (n : Nat) (f : Nat → Int),
    (∀ i, i < n → 0 ≤ f i) → 0 ≤ rangeSum n f
  | 0, _, _ => Int.le_refl 0
  | k + 1, f, h => by
    unfold rangeSum
    have h1 := rangeSum_nonneg k f (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem rangeSum_nonpos : ∀ (n : Nat) (f : Nat → Int),
    (∀ i, i < n → f i ≤ 0) → rangeSum n f ≤ 0
  | 0, _, _ => Int.le_refl 0
  | k + 1, f, h => by
    unfold rangeSum
    have h1 := rangeSum_nonpos k f (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem rangeSum_le_rangeSum : ∀ (n : Nat) (f g : Nat → Int),
    (∀ i, i < n → f i ≤ g i) → rangeSum n f ≤ rangeSum n g
  | 0, _, _, _ => Int.le_refl 0
  | k + 1, f, g, h => by
    unfold rangeSum
    have h1 := rangeSum_le_rangeSum k f g (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem rangeSum_pos_of_nonneg_and_exists_pos : ∀ (n : Nat) (f : Nat → Int),
    (∀ i, i < n → 0 ≤ f i) → (∃ i, i < n ∧ 0 < f i) → 0 < rangeSum n f
  | 0, _, _, ⟨_, hi, _⟩ => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, f, hnn, ⟨i, hi, hpos⟩ => by
    unfold rangeSum
    have hrest_nn := rangeSum_nonneg k f (fun j hj => hnn j (Nat.lt_succ_of_lt hj))
    have hk_nn := hnn k (Nat.lt_succ_self k)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hrest_pos := rangeSum_pos_of_nonneg_and_exists_pos k f
        (fun j hj => hnn j (Nat.lt_succ_of_lt hj)) ⟨i, hlt, hpos⟩
      omega
    · rw [heq] at hpos
      omega

theorem rangeSum_single : ∀ (n m : Nat) (f : Nat → Int),
    m < n → (∀ i, i < n → i ≠ m → f i = 0) → rangeSum n f = f m
  | 0, _, _, hm, _ => False.elim (Nat.not_lt_zero _ hm)
  | k + 1, m, f, hm, hzero => by
    unfold rangeSum
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
    · have hk0 : f k = 0 := hzero k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt)
      have hrec := rangeSum_single k m f hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne)
      rw [hrec, hk0]
      omega
    · rw [heq]
      have hrest0 := rangeSum_zero k f (fun i hi =>
        hzero i (Nat.lt_succ_of_lt hi) (by rw [heq]; exact Nat.ne_of_lt hi))
      rw [hrest0]
      omega

/-- Every nonempty finite set of nonzero indices `< n` has a largest index `m`. -/
theorem exists_max_nonzero : ∀ (n : Nat) (x : Nat → Int),
    (∃ i, i < n ∧ x i ≠ 0) →
    ∃ m, m < n ∧ x m ≠ 0 ∧ ∀ i, m < i → i < n → x i = 0
  | 0, _, ⟨_, hi, _⟩ => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, x, ⟨i, hi, hne⟩ => by
    by_cases hk : x k = 0
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rcases exists_max_nonzero k x ⟨i, hlt, hne⟩ with ⟨m, hm, hxm, hmax⟩
        refine ⟨m, Nat.lt_succ_of_lt hm, hxm, fun j hmj hjn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjlt | hjeq
        · exact hmax j hmj hjlt
        · rw [hjeq]; exact hk
      · rw [heq] at hne; exact False.elim (hne hk)
    · exact ⟨k, Nat.lt_succ_self k, hk, fun j hkj hjn => False.elim (by omega)⟩

/-- Exact integer absolute difference `|a - b|` as a non-negative `Int`. -/
def absDiffInt (a b : Int) : Int :=
  ((a - b).natAbs : Int)

/-- Quadratic form `xᵀ M x` for an `n × n` integer matrix `M`. -/
def quadForm (n : Nat) (M : List (List Int)) (x : Nat → Int) : Int :=
  rangeSum n (fun i => rangeSum n (fun j => x i * matGet M i j * x j))

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hsq := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hsq
    exact hsq

theorem int_sq_pos_of_ne_zero {z : Int} (hz : z ≠ 0) : 0 < z * z := by
  by_cases h : 0 < z
  · exact Int.mul_pos h h
  · have hneg : 0 < -z := by omega
    have hsq := Int.mul_pos hneg hneg
    rw [Int.neg_mul_neg] at hsq
    exact hsq

theorem rangeSum_const : ∀ (n : Nat) (c : Int),
    rangeSum n (fun _ => c) = (n : Int) * c
  | 0, _ => by simp [rangeSum]
  | k + 1, c => by
    simp only [rangeSum, rangeSum_const k c]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

/-- Structural O(n) prefix dot product `∑_{i < n} vecGet a i * vecGet b i`
    avoiding O(n²) repeated `List.getD` traversal during kernel `rfl` reduction. -/
def dotPrefix : Nat → List Int → List Int → Int
  | 0, _, _ => 0
  | n + 1, a, b =>
    let ah := a.headD 0
    let bh := b.headD 0
    ah * bh + dotPrefix n a.tail b.tail

theorem rangeSum_succ_head (k : Nat) (f : Nat → Int) :
    rangeSum (k + 1) f = f 0 + rangeSum k (fun i => f (i + 1)) := by
  induction k with
  | zero => simp [rangeSum]
  | succ m ih =>
    simp only [rangeSum] at ih ⊢
    omega

theorem dotPrefix_eq_rangeSum : ∀ (n : Nat) (a b : List Int),
    dotPrefix n a b = rangeSum n (fun i => vecGet a i * vecGet b i)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    rw [rangeSum_succ_head]
    unfold dotPrefix
    rw [vecGet_headD a, vecGet_headD b, dotPrefix_eq_rangeSum n a.tail b.tail]
    dsimp only
    congr 1
    apply rangeSum_congr
    intro i _
    rw [vecGet_tail a i, vecGet_tail b i]

/-- Transpose a `rows × cols` integer matrix into a `cols × rows` list of columns,
    enabling `O(rows)` column-wise `dotPrefix` inner products without `O(rows²)` `List.getD`. -/
def transposeIntMat (rows cols : Nat) (M : List (List Int)) : List (List Int) :=
  (List.range cols).map (fun j => (List.range rows).map (fun i => matGet M i j))

theorem matGet_transposeIntMat (rows cols : Nat) (M : List (List Int)) (j i : Nat)
    (hj : j < cols) (hi : i < rows) :
    matGet (transposeIntMat rows cols M) j i = matGet M i j := by
  simp [transposeIntMat, matGet, List.getD_eq_getElem?_getD, hj, hi]

/-- Shape predicate for an `n`-element vector
    (compose with domain checkers when rejecting silent zero-padding at the Lean boundary). -/
def VecShape {α : Type} (v : List α) (n : Nat) : Prop :=
  v.length = n

/-- Executable checker for `VecShape`. -/
def vecShapeCheck {α : Type} (v : List α) (n : Nat) : Bool :=
  decide (v.length = n)

theorem vecShape_sound {α : Type} (v : List α) (n : Nat)
    (h : vecShapeCheck v n = true) : VecShape v n := by
  unfold VecShape
  exact of_decide_eq_true h

/-- Shape predicate for an `r × c` dense matrix
    (compose with domain checkers when rejecting silent zero-padding at the Lean boundary). -/
def MatShape {α : Type} (m : List (List α)) (r c : Nat) : Prop :=
  m.length = r ∧ ∀ i, i < r → (m.getD i []).length = c

/-- Executable checker for `MatShape`. -/
def matShapeCheck {α : Type} (m : List (List α)) (r c : Nat) : Bool :=
  decide (m.length = r) && m.all (fun row => decide (row.length = c))

theorem matShape_sound {α : Type} (m : List (List α)) (r c : Nat)
    (h : matShapeCheck m r c = true) : MatShape m r c := by
  unfold matShapeCheck at h
  rw [Bool.and_eq_true] at h
  have hlen : m.length = r := of_decide_eq_true h.1
  refine ⟨hlen, fun i hi => ?_⟩
  have hlt : i < m.length := by omega
  have hmem : m[i]'hlt ∈ m := List.getElem_mem hlt
  have hall := List.all_eq_true.mp h.2 (m[i]'hlt) hmem
  have hget : m.getD i [] = m[i]'hlt := by simp [List.getD_eq_getElem?_getD, hlt]
  rw [hget]
  exact of_decide_eq_true hall

end WorldFold
