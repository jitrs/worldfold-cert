import WorldFold.Basic

/-!
  `WorldFold.Farkas` — Soundness theorem for exact homogeneous
  strictly-positive Farkas / Gordan infeasibility over `Int` (and homogeneously over `ℚⁿ`).
-/

namespace WorldFold.Farkas

/-- Dual combination `v_j = ∑_{k < mIn} H_ineq[k, j] * lam[k] + ∑_{k < mEq} H_eq[k, j] * nu[k]`. -/
def dualComb (mIn mEq : Nat) (hIneq hEq : List (List Int)) (lam nu : List Int) (j : Nat) : Int :=
  rangeSum mIn (fun k => matGet hIneq k j * vecGet lam k) +
  rangeSum mEq (fun k => matGet hEq k j * vecGet nu k)

/-- Executable boolean checker for a Farkas / Gordan infeasibility witness `(lam, nu)`
    with exact input shape checks (rejects silent zero-padding). -/
def farkasInfeasibleCheck (n mIn mEq : Nat)
    (hIneq hEq : List (List Int)) (lam nu : List Int) : Bool :=
  matShapeCheck hIneq mIn n &&
  matShapeCheck hEq mEq n &&
  vecShapeCheck lam mIn &&
  vecShapeCheck nu mEq &&
  rangeAll mIn (fun k => decide (0 ≤ vecGet lam k)) &&
  rangeAll n (fun j => decide (0 ≤ dualComb mIn mEq hIneq hEq lam nu j)) &&
  rangeAny n (fun j => decide (0 < dualComb mIn mEq hIneq hEq lam nu j))

/-- Genuine mathematical proposition (`Prop`):
    There exists NO strictly positive vector `x : Nat → Int` (`∀ j < n, 0 < x j`)
    satisfying `H_ineq · x ≤ 0` and `H_eq · x = 0`. -/
def FarkasInfeasible (n mIn mEq : Nat) (hIneq hEq : List (List Int)) : Prop :=
  ∀ x : Nat → Int,
    (∀ j, j < n → 0 < x j) →
    (∀ k, k < mIn → rangeSum n (fun j => matGet hIneq k j * x j) ≤ 0) →
    (∀ k, k < mEq → rangeSum n (fun j => matGet hEq k j * x j) = 0) →
    False

private theorem mul_nonpos_of_nonneg_nonpos {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h1 : 0 ≤ a * (-b) := Int.mul_nonneg ha (by omega)
  rw [Int.mul_neg] at h1
  omega

/-- Soundness Theorem:
    If `farkasInfeasibleCheck` returns `true` for any dual witness `(lam, nu)`,
    then `FarkasInfeasible n mIn mEq hIneq hEq` holds universally over all `x : Nat → Int`. -/
theorem farkas_infeasible_sound (n mIn mEq : Nat)
    (hIneq hEq : List (List Int)) (lam nu : List Int)
    (h : farkasInfeasibleCheck n mIn mEq hIneq hEq lam nu = true) :
    FarkasInfeasible n mIn mEq hIneq hEq := by
  unfold farkasInfeasibleCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at h
  have hlam : ∀ k, k < mIn → 0 ≤ vecGet lam k := fun k hk =>
    of_decide_eq_true (rangeAll_sound mIn _ h.1.1.2 k hk)
  have hv_nn : ∀ j, j < n → 0 ≤ dualComb mIn mEq hIneq hEq lam nu j := fun j hj =>
    of_decide_eq_true (rangeAll_sound n _ h.1.2 j hj)
  have hv_pos : ∃ j, j < n ∧ 0 < dualComb mIn mEq hIneq hEq lam nu j := by
    rcases rangeAny_sound n _ h.2 with ⟨j, hj, hp⟩
    exact ⟨j, hj, of_decide_eq_true hp⟩
  intro x hx_pos hineq heq
  -- 1. Show LHS = ∑_j dualComb(j) * x(j) > 0
  have hlhs_pos : 0 < rangeSum n (fun j => dualComb mIn mEq hIneq hEq lam nu j * x j) := by
    apply rangeSum_pos_of_nonneg_and_exists_pos
    · intro j hj
      exact Int.mul_nonneg (hv_nn j hj) (Int.le_of_lt (hx_pos j hj))
    · rcases hv_pos with ⟨j, hj, hvp⟩
      exact ⟨j, hj, Int.mul_pos hvp (hx_pos j hj)⟩
  -- 2. Algebraically rewrite LHS via double-sum swap
  have hrewrite :
      rangeSum n (fun j => dualComb mIn mEq hIneq hEq lam nu j * x j) =
      rangeSum mIn (fun k => vecGet lam k * rangeSum n (fun j => matGet hIneq k j * x j)) +
      rangeSum mEq (fun k => vecGet nu k * rangeSum n (fun j => matGet hEq k j * x j)) := by
    have h1 : rangeSum n (fun j => dualComb mIn mEq hIneq hEq lam nu j * x j) =
        rangeSum n (fun j =>
          rangeSum mIn (fun k => (matGet hIneq k j * vecGet lam k) * x j) +
          rangeSum mEq (fun k => (matGet hEq k j * vecGet nu k) * x j)) := by
      apply rangeSum_congr
      intro j _
      unfold dualComb
      rw [Int.add_mul, ← rangeSum_mul_right, ← rangeSum_mul_right]
    rw [h1, rangeSum_add, rangeSum_swap n mIn, rangeSum_swap n mEq]
    congr 1
    · apply rangeSum_congr
      intro k _
      rw [← rangeSum_mul_left]
      apply rangeSum_congr
      intro j _
      rw [Int.mul_comm (matGet hIneq k j) (vecGet lam k), Int.mul_assoc]
    · apply rangeSum_congr
      intro k _
      rw [← rangeSum_mul_left]
      apply rangeSum_congr
      intro j _
      rw [Int.mul_comm (matGet hEq k j) (vecGet nu k), Int.mul_assoc]
  -- 3. Show RHS ≤ 0
  have hterm1 : rangeSum mIn (fun k => vecGet lam k * rangeSum n (fun j => matGet hIneq k j * x j)) ≤ 0 := by
    apply rangeSum_nonpos
    intro k hk
    exact mul_nonpos_of_nonneg_nonpos (hlam k hk) (hineq k hk)
  have hterm2 : rangeSum mEq (fun k => vecGet nu k * rangeSum n (fun j => matGet hEq k j * x j)) = 0 := by
    apply rangeSum_zero
    intro k hk
    rw [heq k hk, Int.mul_zero]
  rw [hrewrite, hterm2] at hlhs_pos
  omega

/-- Homogeneous `ℚⁿ` corollary: if `FarkasInfeasible` holds, there is no rational vector
    `x = u / D ∈ ℚⁿ` (`D > 0`, `∀ j < n, u j > 0`) satisfying `H_ineq u ≤ 0` and `H_eq u = 0`. -/
theorem farkas_infeasible_rat (n mIn mEq : Nat) (hIneq hEq : List (List Int))
    (hinf : FarkasInfeasible n mIn mEq hIneq hEq) :
    ∀ (D : Int) (u : Nat → Int), 0 < D →
      (∀ j, j < n → 0 < u j) →
      (∀ k, k < mIn → rangeSum n (fun j => matGet hIneq k j * u j) ≤ 0) →
      (∀ k, k < mEq → rangeSum n (fun j => matGet hEq k j * u j) = 0) →
      False :=
  fun _ u _ hu hineq heq => hinf u hu hineq heq

end WorldFold.Farkas
