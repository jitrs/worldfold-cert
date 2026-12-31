import WorldFold.Basic
import WorldFold.Cholesky

/-!
  `WorldFold.QpKkt` — Soundness theorems for Convex QP KKT conditions,
  Exact Convex QP Global Optimality, and Approximate Suboptimality Bounds (reusing
  `Cholesky.quadFormLLT_nonneg` for PSD `Q = L Lᵀ`).
  Note: `scale > 0` scales the linear/RHS terms `c, bEq, bIneq` (not the Hessian `Q`).
-/

namespace WorldFold.QpKkt

open WorldFold.Cholesky

/-- Lagrangian gradient entry `g_i = (Q w)_i + c_i · scale + (A_eqᵀ y_eq)_i + (A_ineqᵀ y_ineq)_i`. -/
def gradL (n mEq mIneq : Nat)
    (Q : List (List Int)) (c w : List Int)
    (aEq : List (List Int)) (yEq : List Int)
    (aIneq : List (List Int)) (yIneq : List Int)
    (scale : Int) (i : Nat) : Int :=
  rangeSum n (fun j => matGet Q i j * vecGet w j) +
  vecGet c i * scale +
  rangeSum mEq (fun k => matGet aEq k i * vecGet yEq k) +
  rangeSum mIneq (fun k => matGet aIneq k i * vecGet yIneq k)

/-- Universal first-order KKT specification (`Prop`) with explicit integer tolerances. -/
def QpKktSpec (n mEq mIneq : Nat)
    (Q : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (scale : Int) (pTol1e pTol2e dTol2e cTol3e : Nat) : Prop :=
  -- 0. Strictly positive scale
  0 < scale ∧
  -- 1. Box well-formedness, non-degenerate tolerance, and primal feasibility
  (∀ i, i < n →
    vecGet lower i ≤ vecGet upper i ∧
    (vecGet lower i < vecGet upper i → 2 * (pTol1e : Int) < vecGet upper i - vecGet lower i) ∧
    vecGet lower i - (pTol1e : Int) ≤ vecGet w i ∧
    vecGet w i ≤ vecGet upper i + (pTol1e : Int)) ∧
  -- 2. Linear equality feasibility
  (∀ k, k < mEq →
    -(pTol2e : Int) ≤ rangeSum n (fun j => matGet aEq k j * vecGet w j) - vecGet bEq k * scale ∧
    rangeSum n (fun j => matGet aEq k j * vecGet w j) - vecGet bEq k * scale ≤ (pTol2e : Int)) ∧
  -- 3. Linear inequality feasibility, dual non-negativity, and complementary slackness
  (∀ k, k < mIneq →
    rangeSum n (fun j => matGet aIneq k j * vecGet w j) ≤ vecGet bIneq k * scale + (pTol2e : Int) ∧
    0 ≤ vecGet yIneq k ∧
    -(cTol3e : Int) ≤ vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * vecGet w j) - vecGet bIneq k * scale) ∧
    vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * vecGet w j) - vecGet bIneq k * scale) ≤ (cTol3e : Int)) ∧
  -- 4. Normal-cone stationarity & box complementary slackness
  (∀ i, i < n →
    (vecGet w i + (pTol1e : Int) < vecGet upper i →
      -(dTol2e : Int) ≤ gradL n mEq mIneq Q c w aEq yEq aIneq yIneq scale i) ∧
    (vecGet lower i + (pTol1e : Int) < vecGet w i →
      gradL n mEq mIneq Q c w aEq yEq aIneq yIneq scale i ≤ (dTol2e : Int)) ∧
    (vecGet w i ≤ vecGet lower i + (pTol1e : Int) →
      -(cTol3e : Int) ≤ gradL n mEq mIneq Q c w aEq yEq aIneq yIneq scale i * (vecGet w i - vecGet lower i) ∧
      gradL n mEq mIneq Q c w aEq yEq aIneq yIneq scale i * (vecGet w i - vecGet lower i) ≤ (cTol3e : Int)) ∧
    (vecGet upper i - (pTol1e : Int) ≤ vecGet w i →
      -(cTol3e : Int) ≤ gradL n mEq mIneq Q c w aEq yEq aIneq yIneq scale i * (vecGet upper i - vecGet w i) ∧
      gradL n mEq mIneq Q c w aEq yEq aIneq yIneq scale i * (vecGet upper i - vecGet w i) ≤ (cTol3e : Int)))

private def gradLFast (n mEq mIneq : Nat)
    (Q : List (List Int)) (c w : List Int)
    (aEq : List (List Int)) (yEq : List Int)
    (aIneq : List (List Int)) (yIneq : List Int)
    (scale : Int) (i : Nat) : Int :=
  dotPrefix n (Q.getD i []) w +
  vecGet c i * scale +
  rangeSum mEq (fun k => matGet aEq k i * vecGet yEq k) +
  rangeSum mIneq (fun k => matGet aIneq k i * vecGet yIneq k)

private theorem gradLFast_eq_gradL (n mEq mIneq : Nat)
    (Q : List (List Int)) (c w : List Int)
    (aEq : List (List Int)) (yEq : List Int)
    (aIneq : List (List Int)) (yIneq : List Int)
    (scale : Int) (i : Nat) :
    gradLFast n mEq mIneq Q c w aEq yEq aIneq yIneq scale i =
      gradL n mEq mIneq Q c w aEq yEq aIneq yIneq scale i := by
  unfold gradLFast gradL
  rw [dotPrefix_eq_rangeSum]
  rfl

/-- Executable boolean checker for universal QP KKT conditions with exact input shape checks
    and row-wise `dotPrefix` (rejects silent zero-padding). -/
def qpKktCheck (n mEq mIneq : Nat)
    (Q : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (scale : Int) (pTol1e pTol2e dTol2e cTol3e : Nat) : Bool :=
  matShapeCheck Q n n &&
  vecShapeCheck c n &&
  vecShapeCheck lower n &&
  vecShapeCheck upper n &&
  vecShapeCheck w n &&
  matShapeCheck aEq mEq n &&
  vecShapeCheck bEq mEq &&
  vecShapeCheck yEq mEq &&
  matShapeCheck aIneq mIneq n &&
  vecShapeCheck bIneq mIneq &&
  vecShapeCheck yIneq mIneq &&
  decide (0 < scale) &&
  rangeAll n (fun i =>
    decide (vecGet lower i ≤ vecGet upper i) &&
    (!(decide (vecGet lower i < vecGet upper i)) ||
      decide (2 * (pTol1e : Int) < vecGet upper i - vecGet lower i)) &&
    decide (vecGet lower i - (pTol1e : Int) ≤ vecGet w i) &&
    decide (vecGet w i ≤ vecGet upper i + (pTol1e : Int))) &&
  rangeAll mEq (fun k =>
    absDiffLe (dotPrefix n (aEq.getD k []) w) (vecGet bEq k * scale) pTol2e) &&
  rangeAll mIneq (fun k =>
    let lhs := dotPrefix n (aIneq.getD k []) w
    let rhs := vecGet bIneq k * scale
    decide (lhs ≤ rhs + (pTol2e : Int)) &&
    decide (0 ≤ vecGet yIneq k) &&
    absDiffLe (vecGet yIneq k * (lhs - rhs)) 0 cTol3e) &&
  rangeAll n (fun i =>
    let g := gradLFast n mEq mIneq Q c w aEq yEq aIneq yIneq scale i
    (!(decide (vecGet w i + (pTol1e : Int) < vecGet upper i)) || decide (-(dTol2e : Int) ≤ g)) &&
    (!(decide (vecGet lower i + (pTol1e : Int) < vecGet w i)) || decide (g ≤ (dTol2e : Int))) &&
    (!(decide (vecGet w i ≤ vecGet lower i + (pTol1e : Int))) || absDiffLe (g * (vecGet w i - vecGet lower i)) 0 cTol3e) &&
    (!(decide (vecGet upper i - (pTol1e : Int) ≤ vecGet w i)) || absDiffLe (g * (vecGet upper i - vecGet w i)) 0 cTol3e))

/-- Soundness Theorem for universal QP KKT conditions. -/
theorem qp_kkt_sound (n mEq mIneq : Nat)
    (Q : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (scale : Int) (pTol1e pTol2e dTol2e cTol3e : Nat)
    (h : qpKktCheck n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq scale
          pTol1e pTol2e dTol2e cTol3e = true) :
    QpKktSpec n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq scale
      pTol1e pTol2e dTol2e cTol3e := by
  unfold qpKktCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1.1.2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := rangeAll_sound n _ h.1.1.1.2 i hi
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
    refine ⟨of_decide_eq_true h1.1.1.1, ?_, of_decide_eq_true h1.1.2, of_decide_eq_true h1.2⟩
    intro hlt
    have hnd := h1.1.1.2
    rw [Bool.or_eq_true] at hnd
    rcases hnd with hnot | hwide
    · have hd : decide (vecGet lower i < vecGet upper i) = true := decide_eq_true hlt
      rw [hd] at hnot; exact Bool.noConfusion hnot
    · exact of_decide_eq_true hwide
  · intro k hk
    have h1 := absDiffLe_sound (rangeAll_sound mEq _ h.1.1.2 k hk)
    rw [dotPrefix_eq_rangeSum] at h1
    exact h1
  · intro k hk
    have h1 := rangeAll_sound mIneq _ h.1.2 k hk
    dsimp only at h1
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    have hcs := absDiffLe_sound h1.2
    rw [Int.sub_zero, dotPrefix_eq_rangeSum] at hcs
    have hle := of_decide_eq_true h1.1.1
    rw [dotPrefix_eq_rangeSum] at hle
    exact ⟨hle, of_decide_eq_true h1.1.2, hcs.1, hcs.2⟩
  · intro i hi
    have h1 := rangeAll_sound n _ h.2 i hi
    dsimp only at h1
    rw [gradLFast_eq_gradL] at h1
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt
      have h11 := h1.1.1.1
      rw [Bool.or_eq_true] at h11
      rcases h11 with hnot | hge
      · have hd : decide (vecGet w i + (pTol1e : Int) < vecGet upper i) = true := decide_eq_true hlt
        rw [hd] at hnot; exact Bool.noConfusion hnot
      · exact of_decide_eq_true hge
    · intro hlt
      have h12 := h1.1.1.2
      rw [Bool.or_eq_true] at h12
      rcases h12 with hnot | hle
      · have hd : decide (vecGet lower i + (pTol1e : Int) < vecGet w i) = true := decide_eq_true hlt
        rw [hd] at hnot; exact Bool.noConfusion hnot
      · exact of_decide_eq_true hle
    · intro hle
      have h13 := h1.1.2
      rw [Bool.or_eq_true] at h13
      rcases h13 with hnot | hcs
      · have hd : decide (vecGet w i ≤ vecGet lower i + (pTol1e : Int)) = true := decide_eq_true hle
        rw [hd] at hnot; exact Bool.noConfusion hnot
      · have hs := absDiffLe_sound hcs
        rw [Int.sub_zero] at hs
        exact hs
    · intro hle
      have h14 := h1.2
      rw [Bool.or_eq_true] at h14
      rcases h14 with hnot | hcs
      · have hd : decide (vecGet upper i - (pTol1e : Int) ≤ vecGet w i) = true := decide_eq_true hle
        rw [hd] at hnot; exact Bool.noConfusion hnot
      · have hs := absDiffLe_sound hcs
        rw [Int.sub_zero] at hs
        exact hs

/-- Scaled quadratic objective `2 · (½ xᵀ (L Lᵀ) x + cᵀ x) = xᵀ (L Lᵀ) x + 2 cᵀ x`. -/
def quadObj2 (n : Nat) (L : List (List Int)) (c : List Int) (x : Nat → Int) : Int :=
  quadFormLLT n L x + 2 * rangeSum n (fun i => vecGet c i * x i)

private theorem lltEntry_symm (n : Nat) (L : List (List Int)) (i j : Nat) :
    lltEntry n L i j = lltEntry n L j i := by
  unfold lltEntry
  apply rangeSum_congr
  intro p _
  exact Int.mul_comm _ _

/-- Exact quadratic expansion:
    `quadObj2(w') - quadObj2(w) = dᵀ (L Lᵀ) d + 2 ∑_i ((L Lᵀ w)_i + c_i) d_i`
    where `d_i = w'_i - w_i`. -/
theorem quadObj2_sub_expansion (n : Nat) (L : List (List Int)) (c w : List Int) (w' : Nat → Int) :
    quadObj2 n L c w' - quadObj2 n L c (vecGet w) =
      quadFormLLT n L (fun i => w' i - vecGet w i) +
      2 * rangeSum n (fun i =>
        (rangeSum n (fun j => lltEntry n L i j * vecGet w j) + vecGet c i) *
        (w' i - vecGet w i)) := by
  unfold quadObj2 quadFormLLT
  have hq :
      rangeSum n (fun i => rangeSum n (fun j => w' i * lltEntry n L i j * w' j)) -
      rangeSum n (fun i => rangeSum n (fun j => vecGet w i * lltEntry n L i j * vecGet w j)) =
      rangeSum n (fun i => rangeSum n (fun j =>
        (w' i - vecGet w i) * lltEntry n L i j * (w' j - vecGet w j))) +
      2 * rangeSum n (fun i =>
        rangeSum n (fun j => lltEntry n L i j * vecGet w j) * (w' i - vecGet w i)) := by
    have hcross :
        rangeSum n (fun i => rangeSum n (fun j => (w' i - vecGet w i) * lltEntry n L i j * vecGet w j)) =
        rangeSum n (fun i => rangeSum n (fun j => vecGet w i * lltEntry n L i j * (w' j - vecGet w j))) := by
      rw [rangeSum_swap n n]
      apply rangeSum_congr; intro i _
      apply rangeSum_congr; intro j _
      rw [lltEntry_symm n L j i]
      calc
        (w' j - vecGet w j) * lltEntry n L i j * vecGet w i
            = vecGet w i * ((w' j - vecGet w j) * lltEntry n L i j) := Int.mul_comm _ _
        _ = vecGet w i * (lltEntry n L i j * (w' j - vecGet w j)) := by rw [Int.mul_comm (w' j - vecGet w j)]
        _ = vecGet w i * lltEntry n L i j * (w' j - vecGet w j) := by rw [Int.mul_assoc]
    have hexpand :
        rangeSum n (fun i => rangeSum n (fun j =>
          w' i * lltEntry n L i j * w' j - vecGet w i * lltEntry n L i j * vecGet w j)) =
        rangeSum n (fun i => rangeSum n (fun j =>
          (w' i - vecGet w i) * lltEntry n L i j * (w' j - vecGet w j) +
          ((w' i - vecGet w i) * lltEntry n L i j * vecGet w j +
           vecGet w i * lltEntry n L i j * (w' j - vecGet w j)))) := by
      apply rangeSum_congr; intro i _
      apply rangeSum_congr; intro j _
      have hsub1 : (w' i - vecGet w i) * lltEntry n L i j * (w' j - vecGet w j) =
          w' i * lltEntry n L i j * w' j - w' i * lltEntry n L i j * vecGet w j -
          vecGet w i * lltEntry n L i j * w' j + vecGet w i * lltEntry n L i j * vecGet w j := by
        rw [Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul]
        omega
      have hsub2 : (w' i - vecGet w i) * lltEntry n L i j * vecGet w j =
          w' i * lltEntry n L i j * vecGet w j - vecGet w i * lltEntry n L i j * vecGet w j := by
        rw [Int.sub_mul, Int.sub_mul]
      have hsub3 : vecGet w i * lltEntry n L i j * (w' j - vecGet w j) =
          vecGet w i * lltEntry n L i j * w' j - vecGet w i * lltEntry n L i j * vecGet w j := by
        rw [Int.mul_sub]
      rw [hsub1, hsub2, hsub3]
      omega
    have hlhs :
        rangeSum n (fun i => rangeSum n (fun j => w' i * lltEntry n L i j * w' j)) -
        rangeSum n (fun i => rangeSum n (fun j => vecGet w i * lltEntry n L i j * vecGet w j)) =
        rangeSum n (fun i => rangeSum n (fun j =>
          w' i * lltEntry n L i j * w' j - vecGet w i * lltEntry n L i j * vecGet w j)) := by
      rw [← rangeSum_sub]
      apply rangeSum_congr; intro i _
      rw [rangeSum_sub]
    rw [hlhs, hexpand]
    have hsplit :
        rangeSum n (fun i => rangeSum n (fun j =>
          (w' i - vecGet w i) * lltEntry n L i j * (w' j - vecGet w j) +
          ((w' i - vecGet w i) * lltEntry n L i j * vecGet w j +
           vecGet w i * lltEntry n L i j * (w' j - vecGet w j)))) =
        rangeSum n (fun i => rangeSum n (fun j =>
          (w' i - vecGet w i) * lltEntry n L i j * (w' j - vecGet w j))) +
        (rangeSum n (fun i => rangeSum n (fun j => (w' i - vecGet w i) * lltEntry n L i j * vecGet w j)) +
         rangeSum n (fun i => rangeSum n (fun j => vecGet w i * lltEntry n L i j * (w' j - vecGet w j)))) := by
      have ha :
          rangeSum n (fun i => rangeSum n (fun j =>
            (w' i - vecGet w i) * lltEntry n L i j * (w' j - vecGet w j) +
            ((w' i - vecGet w i) * lltEntry n L i j * vecGet w j +
             vecGet w i * lltEntry n L i j * (w' j - vecGet w j)))) =
          rangeSum n (fun i =>
            rangeSum n (fun j => (w' i - vecGet w i) * lltEntry n L i j * (w' j - vecGet w j)) +
            (rangeSum n (fun j => (w' i - vecGet w i) * lltEntry n L i j * vecGet w j) +
             rangeSum n (fun j => vecGet w i * lltEntry n L i j * (w' j - vecGet w j)))) := by
        apply rangeSum_congr; intro i _
        rw [rangeSum_add, rangeSum_add]
      rw [ha, rangeSum_add, rangeSum_add]
    rw [hsplit, ← hcross]
    have hrow :
        rangeSum n (fun i => rangeSum n (fun j => (w' i - vecGet w i) * lltEntry n L i j * vecGet w j)) =
        rangeSum n (fun i => rangeSum n (fun j => lltEntry n L i j * vecGet w j) * (w' i - vecGet w i)) := by
      apply rangeSum_congr; intro i _
      rw [← rangeSum_mul_right]
      apply rangeSum_congr; intro j _
      calc
        (w' i - vecGet w i) * lltEntry n L i j * vecGet w j
            = (w' i - vecGet w i) * (lltEntry n L i j * vecGet w j) := Int.mul_assoc _ _ _
        _ = (lltEntry n L i j * vecGet w j) * (w' i - vecGet w i) := Int.mul_comm _ _
    rw [hrow]
    omega
  have hlin :
      rangeSum n (fun i => vecGet c i * w' i) - rangeSum n (fun i => vecGet c i * vecGet w i) =
      rangeSum n (fun i => vecGet c i * (w' i - vecGet w i)) := by
    rw [← rangeSum_sub]
    apply rangeSum_congr; intro i _
    rw [Int.mul_sub]
  have hadd :
      rangeSum n (fun i =>
        (rangeSum n (fun j => lltEntry n L i j * vecGet w j) + vecGet c i) * (w' i - vecGet w i)) =
      rangeSum n (fun i =>
        rangeSum n (fun j => lltEntry n L i j * vecGet w j) * (w' i - vecGet w i)) +
      rangeSum n (fun i => vecGet c i * (w' i - vecGet w i)) := by
    rw [← rangeSum_add]
    apply rangeSum_congr; intro i _
    rw [Int.add_mul]
  rw [hadd]
  dsimp only
  omega

private theorem gradL_decomp (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c w : List Int)
    (aEq : List (List Int)) (yEq : List Int)
    (aIneq : List (List Int)) (yIneq : List Int)
    (hQ : ∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j)
    (w' : Nat → Int) :
    rangeSum n (fun i => gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i * (w' i - vecGet w i)) =
    rangeSum n (fun i =>
      (rangeSum n (fun j => lltEntry n L i j * vecGet w j) + vecGet c i) * (w' i - vecGet w i)) +
    rangeSum mEq (fun k =>
      vecGet yEq k * (rangeSum n (fun j => matGet aEq k j * w' j) -
                      rangeSum n (fun j => matGet aEq k j * vecGet w j))) +
    rangeSum mIneq (fun k =>
      vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) -
                        rangeSum n (fun j => matGet aIneq k j * vecGet w j))) := by
  have h1 :
      rangeSum n (fun i => gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i * (w' i - vecGet w i)) =
      rangeSum n (fun i =>
        ((rangeSum n (fun j => lltEntry n L i j * vecGet w j) + vecGet c i) * (w' i - vecGet w i) +
         rangeSum mEq (fun k => (matGet aEq k i * vecGet yEq k) * (w' i - vecGet w i))) +
        rangeSum mIneq (fun k => (matGet aIneq k i * vecGet yIneq k) * (w' i - vecGet w i))) := by
    apply rangeSum_congr; intro i hi
    unfold gradL
    have hqi : rangeSum n (fun j => matGet Q i j * vecGet w j) =
        rangeSum n (fun j => lltEntry n L i j * vecGet w j) := by
      apply rangeSum_congr; intro j hj; rw [hQ i j hi hj]
    rw [hqi, Int.mul_one, Int.add_mul, Int.add_mul, ← rangeSum_mul_right, ← rangeSum_mul_right]
  rw [h1, rangeSum_add, rangeSum_add, rangeSum_swap n mEq, rangeSum_swap n mIneq]
  congr 1
  · congr 1
    apply rangeSum_congr; intro k _
    rw [← rangeSum_sub, ← rangeSum_mul_left]
    apply rangeSum_congr; intro j _
    rw [← Int.mul_sub, Int.mul_comm (matGet aEq k j) (vecGet yEq k), Int.mul_assoc]
  · apply rangeSum_congr; intro k _
    rw [← rangeSum_sub, ← rangeSum_mul_left]
    apply rangeSum_congr; intro j _
    rw [← Int.mul_sub, Int.mul_comm (matGet aIneq k j) (vecGet yIneq k), Int.mul_assoc]

/-- Global Optimality Theorem:
    For any exact KKT point `w` of a convex QP with PSD Hessian `Q = L Lᵀ`,
    `quadObj2(w) ≤ quadObj2(w')` for every feasible `w' : Nat → Int`. -/
theorem qp_exact_global_opt (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (hQ : ∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j)
    (hkkt : QpKktSpec n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq 1 0 0 0 0)
    (w' : Nat → Int)
    (hBox' : ∀ i, i < n → vecGet lower i ≤ w' i ∧ w' i ≤ vecGet upper i)
    (hEq' : ∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * w' j) = vecGet bEq k)
    (hIneq' : ∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * w' j) ≤ vecGet bIneq k) :
    quadObj2 n L c (vecGet w) ≤ quadObj2 n L c w' := by
  rcases hkkt with ⟨_, _, hEq, hIneq, hStat⟩
  have hdiff := quadObj2_sub_expansion n L c w w'
  have hpsd := quadFormLLT_nonneg n L (fun i => w' i - vecGet w i)
  -- Show ∑_i gradL(i) * (w'_i - w_i) ≥ 0
  have hgrad_nn : 0 ≤ rangeSum n (fun i =>
      gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i * (w' i - vecGet w i)) := by
    apply rangeSum_nonneg
    intro i hi
    have hsi := hStat i hi
    have hbi := hBox' i hi
    by_cases hgt : vecGet w i < w' i
    · have hwu : vecGet w i + (0 : Nat) < vecGet upper i := by omega
      have hg0 : 0 ≤ gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i := by
        have := hsi.1 hwu; omega
      exact Int.mul_nonneg hg0 (by omega)
    · by_cases hlt : w' i < vecGet w i
      · have hlw : vecGet lower i + (0 : Nat) < vecGet w i := by omega
        have hg0 : gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i ≤ 0 := by
          have := hsi.2.1 hlw; omega
        have hpos : 0 ≤ (-gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i) * (vecGet w i - w' i) :=
          Int.mul_nonneg (by omega) (by omega)
        have hrew : (-gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i) * (vecGet w i - w' i) =
            gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i * (w' i - vecGet w i) := by
          rw [Int.neg_mul, Int.mul_sub, Int.mul_sub]; omega
        omega
      · have heq : w' i - vecGet w i = 0 := by omega
        rw [heq, Int.mul_zero]
        exact Int.le_refl 0
  -- Decompose ∑_i gradL(i) * d_i into objective gradient + equality dual + inequality dual
  have hdecomp := gradL_decomp n mEq mIneq Q L c w aEq yEq aIneq yIneq hQ w'
  -- Equality dual term = 0
  have heq_zero :
      rangeSum mEq (fun k =>
        vecGet yEq k * (rangeSum n (fun j => matGet aEq k j * w' j) -
                        rangeSum n (fun j => matGet aEq k j * vecGet w j))) = 0 := by
    apply rangeSum_zero; intro k hk
    have h1 := hEq k hk
    have h2 := hEq' k hk
    rw [Int.mul_one] at h1
    have h3 : rangeSum n (fun j => matGet aEq k j * vecGet w j) = vecGet bEq k := by omega
    rw [h2, h3, Int.sub_self, Int.mul_zero]
  -- Inequality dual term ≤ 0
  have hineq_np :
      rangeSum mIneq (fun k =>
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) -
                          rangeSum n (fun j => matGet aIneq k j * vecGet w j))) ≤ 0 := by
    apply rangeSum_nonpos; intro k hk
    rcases hIneq k hk with ⟨_, hy_nn, hcs1, hcs2⟩
    rw [Int.mul_one] at hcs1 hcs2
    have hcs0 : vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * vecGet w j) - vecGet bIneq k) = 0 := by
      omega
    have hle' := hIneq' k hk
    have hterm_np : vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) - vecGet bIneq k) ≤ 0 := by
      have hpos : 0 ≤ vecGet yIneq k * (vecGet bIneq k - rangeSum n (fun j => matGet aIneq k j * w' j)) :=
        Int.mul_nonneg hy_nn (by omega)
      have hrew : vecGet yIneq k * (vecGet bIneq k - rangeSum n (fun j => matGet aIneq k j * w' j)) =
          -(vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) - vecGet bIneq k)) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      omega
    have hsplit_k :
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) -
                          rangeSum n (fun j => matGet aIneq k j * vecGet w j)) =
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) - vecGet bIneq k) -
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * vecGet w j) - vecGet bIneq k) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
    rw [hsplit_k, hcs0]
    omega
  rw [hdecomp, heq_zero] at hgrad_nn
  omega

/-- Genuine self-contained Exact Convex QP Global Optimality proposition (`Prop`):
    `Q = L Lᵀ` is strictly positive definite, `w` itself is exact primal-feasible, AND
    `w` minimizes `quadObj2 n L c` over ALL feasible integer vectors `w' : Nat → Int`. -/
def QpExactGlobalOpt (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (aIneq : List (List Int)) (bIneq : List Int) : Prop :=
  IsPositiveDefiniteLLT n L ∧
  (∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j) ∧
  (∀ i, i < n → vecGet lower i ≤ vecGet w i ∧ vecGet w i ≤ vecGet upper i) ∧
  (∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * vecGet w j) = vecGet bEq k) ∧
  (∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * vecGet w j) ≤ vecGet bIneq k) ∧
  ∀ w' : Nat → Int,
    (∀ i, i < n → vecGet lower i ≤ w' i ∧ w' i ≤ vecGet upper i) →
    (∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * w' j) = vecGet bEq k) →
    (∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * w' j) ≤ vecGet bIneq k) →
    quadObj2 n L c (vecGet w) ≤ quadObj2 n L c w'

/-- Atomic executable checker combining exact Cholesky factorization `Q = L Lᵀ` (`scale=1, tol=0`)
    and exact QP KKT optimality (`scale=1`, all tolerances `0`), closing any unverified `hQ` gap. -/
def qpExactGlobalOptCheck (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int) : Bool :=
  choleskySpdCheck n Q L 1 0 &&
  qpKktCheck n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq 1 0 0 0 0

/-- Soundness Theorem:
    `qpExactGlobalOptCheck = true → QpExactGlobalOpt` (verifies `Q = L Lᵀ`, primal feasibility of `w`,
    and global optimality atomically). -/
theorem qp_exact_global_opt_sound (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (h : qpExactGlobalOptCheck n mEq mIneq Q L c lower upper w aEq bEq yEq aIneq bIneq yIneq = true) :
    QpExactGlobalOpt n mEq mIneq Q L c lower upper w aEq bEq aIneq bIneq := by
  unfold qpExactGlobalOptCheck at h
  rw [Bool.and_eq_true] at h
  have hchol := cholesky_spd_sound n Q L 1 0 h.1
  have hkkt := qp_kkt_sound n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq 1 0 0 0 0 h.2
  have hQ : ∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j := by
    intro i j hi hj
    have hr := hchol.2.2.2.1 i j hi hj
    rw [Int.mul_one] at hr
    omega
  have hBoxW : ∀ i, i < n → vecGet lower i ≤ vecGet w i ∧ vecGet w i ≤ vecGet upper i := by
    intro i hi
    have hb := hkkt.2.1 i hi
    omega
  have hEqW : ∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * vecGet w j) = vecGet bEq k := by
    intro k hk
    have he := hkkt.2.2.1 k hk
    rw [Int.mul_one] at he
    omega
  have hIneqW : ∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * vecGet w j) ≤ vecGet bIneq k := by
    intro k hk
    have hi := hkkt.2.2.2.1 k hk
    rw [Int.mul_one] at hi
    omega
  exact ⟨hchol.2.2.2.2, hQ, hBoxW, hEqW, hIneqW, fun w' hB hE hI =>
    qp_exact_global_opt n mEq mIneq Q L c lower upper w aEq bEq yEq aIneq bIneq yIneq
      hQ hkkt w' hB hE hI⟩

/-- Approximate Suboptimality Bound for `dTol2, cTol3, pTol2 ≥ 0` (`scale = 1`, `pTol1 = 0`, `Q = L Lᵀ`):
    proves an explicit certified upper bound on `quadObj2(w) - quadObj2(w')` for ALL
    feasible `w'` within box diameter `|w'_i - w_i| ≤ boxDiam` and equality dual bound `|yEq[k]| ≤ yBound`.
    Note: when `pTol2 > 0`, candidate `w` is only `pTol2`-approximately feasible (it may violate
    linear equalities/inequalities by up to `pTol2`); set `pTol2 = 0` for exact feasibility of `w`. -/
theorem qp_approx_subopt_bound (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (pTol2 dTol2 cTol3 boxDiam yBound : Nat)
    (hQ : ∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j)
    (hkkt : QpKktSpec n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq
              1 0 pTol2 dTol2 cTol3)
    (hyBound : ∀ k, k < mEq → -(yBound : Int) ≤ vecGet yEq k ∧ vecGet yEq k ≤ (yBound : Int))
    (w' : Nat → Int)
    (hBox' : ∀ i, i < n → vecGet lower i ≤ w' i ∧ w' i ≤ vecGet upper i)
    (hDiam : ∀ i, i < n → -(boxDiam : Int) ≤ w' i - vecGet w i ∧ w' i - vecGet w i ≤ (boxDiam : Int))
    (hEq' : ∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * w' j) = vecGet bEq k)
    (hIneq' : ∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * w' j) ≤ vecGet bIneq k) :
    quadObj2 n L c (vecGet w) - quadObj2 n L c w' ≤
      2 * ((n : Int) * ((dTol2 : Int) * (boxDiam : Int)) +
           (mEq : Int) * ((yBound : Int) * (pTol2 : Int)) +
           (mIneq : Int) * (cTol3 : Int)) := by
  rcases hkkt with ⟨_, _, hEq, hIneq, hStat⟩
  have hdiff := quadObj2_sub_expansion n L c w w'
  have hpsd := quadFormLLT_nonneg n L (fun i => w' i - vecGet w i)
  -- 1. Lower bound ∑_i gradL(i) * (w'_i - w_i) ≥ - n * (dTol2 * boxDiam)
  have hgrad_lb :
      -((n : Int) * ((dTol2 : Int) * (boxDiam : Int))) ≤
      rangeSum n (fun i =>
        gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i * (w' i - vecGet w i)) := by
    have hconst : rangeSum n (fun _ => -((dTol2 : Int) * (boxDiam : Int))) =
        -((n : Int) * ((dTol2 : Int) * (boxDiam : Int))) := by
      rw [rangeSum_const n _, Int.mul_neg]
    rw [← hconst]
    apply rangeSum_le_rangeSum
    intro i hi
    have hsi := hStat i hi
    have hbi := hBox' i hi
    have hdi := hDiam i hi
    by_cases hgt : vecGet w i < w' i
    · have hwu : vecGet w i + (0 : Nat) < vecGet upper i := by omega
      have hg : -(dTol2 : Int) ≤ gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i := hsi.1 hwu
      have h1 := Int.mul_le_mul_of_nonneg_right hg (show 0 ≤ w' i - vecGet w i by omega)
      have h2 := Int.mul_le_mul_of_nonneg_left hdi.2 (show 0 ≤ (dTol2 : Int) by omega)
      rw [Int.neg_mul] at h1
      omega
    · by_cases hlt : w' i < vecGet w i
      · have hlw : vecGet lower i + (0 : Nat) < vecGet w i := by omega
        have hg : gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i ≤ (dTol2 : Int) := hsi.2.1 hlw
        have h1 : -(dTol2 : Int) * (vecGet w i - w' i) ≤
            (-gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i) * (vecGet w i - w' i) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (show 0 ≤ vecGet w i - w' i by omega)
        have hrew : (-gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i) * (vecGet w i - w' i) =
            gradL n mEq mIneq Q c w aEq yEq aIneq yIneq 1 i * (w' i - vecGet w i) := by
          rw [Int.neg_mul, Int.mul_sub, Int.mul_sub]; omega
        have h2 := Int.mul_le_mul_of_nonneg_left (show vecGet w i - w' i ≤ (boxDiam : Int) by omega)
          (show 0 ≤ (dTol2 : Int) by omega)
        rw [Int.neg_mul] at h1
        omega
      · have heq0 : w' i - vecGet w i = 0 := by omega
        have hnn : 0 ≤ (dTol2 : Int) * (boxDiam : Int) := Int.mul_nonneg (by omega) (by omega)
        rw [heq0, Int.mul_zero]
        omega
  -- 2. Same algebraic decomposition as exact theorem
  have hdecomp := gradL_decomp n mEq mIneq Q L c w aEq yEq aIneq yIneq hQ w'
  -- 3. Upper bound equality dual residual term ≤ mEq * (yBound * pTol2)
  have heq_ub :
      rangeSum mEq (fun k =>
        vecGet yEq k * (rangeSum n (fun j => matGet aEq k j * w' j) -
                        rangeSum n (fun j => matGet aEq k j * vecGet w j))) ≤
      (mEq : Int) * ((yBound : Int) * (pTol2 : Int)) := by
    rw [← rangeSum_const mEq ((yBound : Int) * (pTol2 : Int))]
    apply rangeSum_le_rangeSum; intro k hk
    have hr := hEq k hk
    rw [Int.mul_one] at hr
    rw [hEq' k hk]
    have hyk := hyBound k hk
    have hdiff_bd : -(pTol2 : Int) ≤ vecGet bEq k - rangeSum n (fun j => matGet aEq k j * vecGet w j) ∧
        vecGet bEq k - rangeSum n (fun j => matGet aEq k j * vecGet w j) ≤ (pTol2 : Int) := by
      constructor <;> omega
    by_cases hysign : 0 ≤ vecGet yEq k
    · have h1 := Int.mul_le_mul_of_nonneg_left hdiff_bd.2 hysign
      have h2 := Int.mul_le_mul_of_nonneg_right hyk.2 (show 0 ≤ (pTol2 : Int) by omega)
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_left (show -(vecGet bEq k - rangeSum n (fun j => matGet aEq k j * vecGet w j)) ≤ (pTol2 : Int) by omega)
        (show 0 ≤ -vecGet yEq k by omega)
      have h2 := Int.mul_le_mul_of_nonneg_right (show -vecGet yEq k ≤ (yBound : Int) by omega)
        (show 0 ≤ (pTol2 : Int) by omega)
      rw [Int.neg_mul_neg] at h1
      omega
  -- 4. Upper bound inequality dual term ≤ mIneq * cTol3
  have hineq_ub :
      rangeSum mIneq (fun k =>
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) -
                          rangeSum n (fun j => matGet aIneq k j * vecGet w j))) ≤
      (mIneq : Int) * (cTol3 : Int) := by
    rw [← rangeSum_const mIneq (cTol3 : Int)]
    apply rangeSum_le_rangeSum; intro k hk
    rcases hIneq k hk with ⟨_, hy_nn, hcs1, _⟩
    rw [Int.mul_one] at hcs1
    have hle' := hIneq' k hk
    have hterm_np : vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) - vecGet bIneq k) ≤ 0 := by
      have hpos : 0 ≤ vecGet yIneq k * (vecGet bIneq k - rangeSum n (fun j => matGet aIneq k j * w' j)) :=
        Int.mul_nonneg hy_nn (by omega)
      have hrew : vecGet yIneq k * (vecGet bIneq k - rangeSum n (fun j => matGet aIneq k j * w' j)) =
          -(vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) - vecGet bIneq k)) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      omega
    have hsplit_k :
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) -
                          rangeSum n (fun j => matGet aIneq k j * vecGet w j)) =
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * w' j) - vecGet bIneq k) -
        vecGet yIneq k * (rangeSum n (fun j => matGet aIneq k j * vecGet w j) - vecGet bIneq k) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
    rw [hsplit_k]
    omega
  rw [hdecomp] at hgrad_lb
  omega

/-- Executable combined checker for `qp_approx_subopt_bound`: verifies `Q = L Lᵀ` (`scale=1, tol=0`),
    approximate KKT (`scale=1, pTol1=0`) with checker-boundary shape checks, and equality dual
    bound `|yEq[k]| ≤ yBound`.
    Note: `boxDiam` is NOT checked inside `qpApproxSuboptCheck`; callers supply `hDiam`
    (`∀ i < n, |w' i - w_i| ≤ boxDiam`) when applying `qp_approx_subopt_sound`. -/
def qpApproxSuboptCheck (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (pTol2 dTol2 cTol3 yBound : Nat) : Bool :=
  choleskySpdCheck n Q L 1 0 &&
  qpKktCheck n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq 1 0 pTol2 dTol2 cTol3 &&
  rangeAll mEq (fun k => absDiffLe (vecGet yEq k) 0 yBound)

/-- Atomic executable soundness theorem for approximate convex QP suboptimality (`pTol2`-approx feasible `w`). -/
theorem qp_approx_subopt_sound (n mEq mIneq : Nat)
    (Q L : List (List Int)) (c lower upper w : List Int)
    (aEq : List (List Int)) (bEq yEq : List Int)
    (aIneq : List (List Int)) (bIneq yIneq : List Int)
    (pTol2 dTol2 cTol3 boxDiam yBound : Nat)
    (h : qpApproxSuboptCheck n mEq mIneq Q L c lower upper w aEq bEq yEq aIneq bIneq yIneq
          pTol2 dTol2 cTol3 yBound = true) :
    ∀ w' : Nat → Int,
      (∀ i, i < n → vecGet lower i ≤ w' i ∧ w' i ≤ vecGet upper i) →
      (∀ i, i < n → -(boxDiam : Int) ≤ w' i - vecGet w i ∧ w' i - vecGet w i ≤ (boxDiam : Int)) →
      (∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * w' j) = vecGet bEq k) →
      (∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * w' j) ≤ vecGet bIneq k) →
      quadObj2 n L c (vecGet w) - quadObj2 n L c w' ≤
        2 * ((n : Int) * ((dTol2 : Int) * (boxDiam : Int)) +
             (mEq : Int) * ((yBound : Int) * (pTol2 : Int)) +
             (mIneq : Int) * (cTol3 : Int)) := by
  unfold qpApproxSuboptCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hchol := cholesky_spd_sound n Q L 1 0 h.1.1
  have hkkt := qp_kkt_sound n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq
    1 0 pTol2 dTol2 cTol3 h.1.2
  have hQ : ∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j := by
    intro i j hi hj
    have hr := hchol.2.2.2.1 i j hi hj
    rw [Int.mul_one] at hr; omega
  have hyBound : ∀ k, k < mEq → -(yBound : Int) ≤ vecGet yEq k ∧ vecGet yEq k ≤ (yBound : Int) := by
    intro k hk
    have hb := absDiffLe_sound (rangeAll_sound mEq _ h.2 k hk)
    rw [Int.sub_zero] at hb; exact hb
  intro w' hBox' hDiam hEq' hIneq'
  exact qp_approx_subopt_bound n mEq mIneq Q L c lower upper w aEq bEq yEq aIneq bIneq yIneq
    pTol2 dTol2 cTol3 boxDiam yBound hQ hkkt hyBound w' hBox' hDiam hEq' hIneq'

end WorldFold.QpKkt
