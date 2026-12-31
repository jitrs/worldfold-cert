import WorldFold.Basic

/-!
  `WorldFold.OrderMono` — Order-statistics & monotonicity Soundness template
  (shared foundation for `Conformal`, `PAVA`, `BH-FDR`, `CRPS`, `Wasserstein`, and `VaR/CVaR`).
-/

namespace WorldFold.OrderMono

/-- Structural O(n) traversal helper checking `xs[0] ≤ xs[1] ≤ ... ≤ xs[steps]` without O(n²) `List.getD`. -/
private def isNonDecreasingSteps : Nat → List Int → Bool
  | 0, _ => true
  | k + 1, xs =>
    decide (xs.headD 0 ≤ xs.tail.headD 0) && isNonDecreasingSteps k xs.tail

/-- Boolean O(n) structural-traversal check that integer list `xs` has exact length `n` and is
    non-decreasing (rejects silent zero-padding). -/
def isNonDecreasingCheck (n : Nat) (xs : List Int) : Bool :=
  decide (xs.length = n) && isNonDecreasingSteps (n - 1) xs

/-- Mathematical proposition: `xs` has at least `n` elements and is non-decreasing on `[0, n)`. -/
def IsNonDecreasing (n : Nat) (xs : List Int) : Prop :=
  n ≤ xs.length ∧ ∀ i j, i ≤ j → j < n → vecGet xs i ≤ vecGet xs j

private theorem isNonDecreasingSteps_sound : ∀ (steps : Nat) (xs : List Int),
    isNonDecreasingSteps steps xs = true →
    ∀ i, i < steps → vecGet xs i ≤ vecGet xs (i + 1)
  | 0, _, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, xs, h, i, hi => by
    unfold isNonDecreasingSteps at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      rw [← vecGet_headD xs, ← vecGet_tail xs 0, ← vecGet_headD xs.tail]
      exact of_decide_eq_true h.1
    | succ j =>
      have htail := isNonDecreasingSteps_sound k xs.tail h.2 j (by omega)
      rw [vecGet_tail xs j, vecGet_tail xs (j + 1)] at htail
      exact htail

theorem isNonDecreasing_sound (n : Nat) (xs : List Int)
    (h : isNonDecreasingCheck n xs = true) :
    IsNonDecreasing n xs := by
  unfold isNonDecreasingCheck at h
  rw [Bool.and_eq_true] at h
  have hlen : xs.length = n := of_decide_eq_true h.1
  refine ⟨Nat.le_of_eq hlen.symm, fun i j hij hj => ?_⟩
  have hstep : ∀ k, k + 1 < n → vecGet xs k ≤ vecGet xs (k + 1) := fun k hk =>
    isNonDecreasingSteps_sound (n - 1) xs h.2 k (by omega)
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    rw [hi0]
    exact Int.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · rw [heq]; exact Int.le_refl _
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      exact Int.le_trans (ih hik (Nat.lt_of_succ_lt hj)) (hstep k hj)

private theorem isNonDecreasingSteps_of_mono : ∀ (steps : Nat) (xs : List Int),
    (∀ i, i < steps → vecGet xs i ≤ vecGet xs (i + 1)) →
    isNonDecreasingSteps steps xs = true
  | 0, _, _ => rfl
  | k + 1, xs, h => by
    unfold isNonDecreasingSteps
    rw [Bool.and_eq_true]
    constructor
    · rw [vecGet_headD xs, vecGet_headD xs.tail, vecGet_tail xs 0]
      exact decide_eq_true (h 0 (Nat.zero_lt_succ k))
    · exact isNonDecreasingSteps_of_mono k xs.tail (fun i hi => by
        rw [vecGet_tail xs i, vecGet_tail xs (i + 1)]
        exact h (i + 1) (Nat.succ_lt_succ hi))

/-- Exact equivalence between the executable checker and exact-length `IsNonDecreasing`. -/
theorem isNonDecreasingCheck_iff (n : Nat) (xs : List Int) :
    isNonDecreasingCheck n xs = true ↔ xs.length = n ∧ IsNonDecreasing n xs := by
  constructor
  · intro h
    have hlen : xs.length = n := by
      unfold isNonDecreasingCheck at h
      rw [Bool.and_eq_true] at h
      exact of_decide_eq_true h.1
    exact ⟨hlen, isNonDecreasing_sound n xs h⟩
  · rintro ⟨hlen, hmono⟩
    unfold isNonDecreasingCheck
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hlen,
      isNonDecreasingSteps_of_mono (n - 1) xs (fun i hi => hmono.2 i (i + 1) (Nat.le_succ i) (by omega))⟩

end WorldFold.OrderMono
