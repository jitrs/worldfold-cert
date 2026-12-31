import WorldFold.Basic
import WorldFold.OrderMono

/-!
  `WorldFold.ConformalPava` — Soundness theorems for conformal calibration & PAVA:
  1. Weighted Conformal Prediction empirical calibration coverage & symmetric interval equivalence
     (`conformal_coverage_sound`; receipt on the calibration set — does not formalize
     exchangeability or out-of-sample probabilistic coverage).
  2. PAVA Isotonic Regression Global Optimality over ALL non-decreasing `g : Nat → Int` and `ℚⁿ`
     via Abel summation-by-parts (`pava_global_opt_sound`, `pava_global_opt_sound_rat`; candidate `f`
     lies on the integer lattice — fractional optima require pre-scaling).
-/

namespace WorldFold.ConformalPava

open WorldFold.OrderMono

/-! ### 1. Weighted Conformal Prediction Empirical Calibration Coverage -/

/-- Weighted sum of calibration weights whose score satisfies `s_i ≤ q`. -/
def coveredWeightSum (n : Nat) (scores weights : List Int) (q : Int) : Int :=
  rangeSum n (fun i => if decide (vecGet scores i ≤ q) then vecGet weights i else 0)

/-- Empirical Weighted Conformal Calibration Coverage Specification (`Prop`):
    1. Calibration scores are sorted non-decreasing and weights are non-negative;
    2. Threshold `q ≥ 0` achieves exact cross-multiplied empirical coverage on the calibration set
       `(α_den - α_num) * ∑ w_i ≤ α_den * ∑_{s_i ≤ q} w_i`;
    3. Symmetric interval equivalence: `∀ y, |y - yHat| ≤ q ↔ yHat - q ≤ y ∧ y ≤ yHat + q`.
    (Does not formalize exchangeability or new-sample probabilistic coverage.) -/
def ConformalCoverageSpec (n : Nat) (scores weights : List Int)
    (yHat q alphaNum alphaDen : Int) : Prop :=
  IsNonDecreasing n scores ∧
  (∀ i, i < n → 0 ≤ vecGet weights i) ∧
  0 < rangeSum n (vecGet weights) ∧
  0 ≤ q ∧ 0 ≤ alphaNum ∧ alphaNum ≤ alphaDen ∧ 0 < alphaDen ∧
  (alphaDen - alphaNum) * rangeSum n (vecGet weights) ≤
    alphaDen * coveredWeightSum n scores weights q ∧
  ∀ y : Int, absDiffInt y yHat ≤ q ↔ (yHat - q ≤ y ∧ y ≤ yHat + q)

/-- Structural O(n) single-pass scanner computing `(allWeightsNonneg, totalW, coveredW)`. -/
private def conformalScan : Nat → List Int → List Int → Int → Bool × Int × Int
  | 0, _, _, _ => (true, 0, 0)
  | k + 1, scores, weights, q =>
    let si := scores.headD 0
    let wi := weights.headD 0
    let (okRest, totRest, covRest) := conformalScan k scores.tail weights.tail q
    (decide (0 ≤ wi) && okRest, wi + totRest, (if decide (si ≤ q) then wi else 0) + covRest)

private theorem conformalScan_spec : ∀ (n : Nat) (scores weights : List Int) (q : Int),
    let res := conformalScan n scores weights q
    (res.1 = true → ∀ i, i < n → 0 ≤ vecGet weights i) ∧
    res.2.1 = rangeSum n (vecGet weights) ∧
    res.2.2 = coveredWeightSum n scores weights q
  | 0, _, _, _ =>
    ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), rfl, rfl⟩
  | k + 1, scores, weights, q => by
    have ih := conformalScan_spec k scores.tail weights.tail q
    unfold conformalScan
    unfold coveredWeightSum at ih ⊢
    dsimp only at ih ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro hok i hi
      rw [Bool.and_eq_true] at hok
      cases i with
      | zero => rw [← vecGet_headD weights]; exact of_decide_eq_true hok.1
      | succ j => rw [← vecGet_tail weights j]; exact ih.1 hok.2 j (Nat.lt_of_succ_lt_succ hi)
    · rw [rangeSum_succ_head, vecGet_headD weights, ih.2.1]
      congr 1; apply rangeSum_congr; intro i _; exact vecGet_tail weights i
    · rw [rangeSum_succ_head, vecGet_headD scores, vecGet_headD weights, ih.2.2]
      congr 1; apply rangeSum_congr; intro i _
      rw [vecGet_tail scores i, vecGet_tail weights i]

/-- Executable O(n) structural-traversal checker for empirical weighted calibration coverage
    with exact length checks on `scores` and `weights` (rejects silent zero-padding). -/
def conformalCoverageCheck (n : Nat) (scores weights : List Int)
    (q alphaNum alphaDen : Int) : Bool :=
  let (wNonneg, totalW, covW) := conformalScan n scores weights q
  isNonDecreasingCheck n scores &&
  vecShapeCheck weights n &&
  wNonneg &&
  decide (0 < totalW) &&
  decide (0 ≤ q) &&
  decide (0 ≤ alphaNum) &&
  decide (alphaNum ≤ alphaDen) &&
  decide (0 < alphaDen) &&
  decide ((alphaDen - alphaNum) * totalW ≤ alphaDen * covW)

/-- Soundness Theorem for empirical Weighted Conformal Coverage. -/
theorem conformal_coverage_sound (n : Nat) (scores weights : List Int)
    (yHat q alphaNum alphaDen : Int)
    (h : conformalCoverageCheck n scores weights q alphaNum alphaDen = true) :
    ConformalCoverageSpec n scores weights yHat q alphaNum alphaDen := by
  have hscan := conformalScan_spec n scores weights q
  unfold conformalCoverageCheck at h
  dsimp only at h hscan
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hmono, _, hnn, htotPos, hdenPos, ha0, ha1, hqnn, hcov⟩
  refine ⟨isNonDecreasing_sound n scores hmono,
          hscan.1 hnn,
          by rw [← hscan.2.1]; exact of_decide_eq_true htotPos,
          of_decide_eq_true hdenPos,
          of_decide_eq_true ha0,
          of_decide_eq_true ha1,
          of_decide_eq_true hqnn,
          by rw [← hscan.2.1, ← hscan.2.2]; exact of_decide_eq_true hcov, ?_⟩
  intro y
  unfold absDiffInt
  omega

/-! ### 2. PAVA Isotonic Regression Global Optimality -/

/-- Weighted squared error `∑_{i < n} w_i * (g i - y_i)²`. -/
def weightedSqLoss (n : Nat) (w y : List Int) (g : Nat → Int) : Int :=
  rangeSum n (fun i => vecGet w i * ((g i - vecGet y i) * (g i - vecGet y i)))

/-- Genuine PAVA Global Optimality (`Prop`):
    `f` is non-decreasing and achieves global minimum weighted squared error over
    EVERY non-decreasing function `g : Nat → Int` (`∀ i ≤ j < n, g i ≤ g j`). -/
def PavaGlobalOpt (n : Nat) (w y f : List Int) : Prop :=
  IsNonDecreasing n f ∧
  ∀ g : Nat → Int,
    (∀ i j, i ≤ j → j < n → g i ≤ g j) →
    weightedSqLoss n w y (vecGet f) ≤ weightedSqLoss n w y g

/-- Structural O(n) traversal single-pass PAVA KKT scanner maintaining the running weighted residual
    prefix sum `acc = ∑_{i < k} w_i (f_i - y_i)`, avoiding O(n³) repeated `residualPrefix`.
    Kept private so callers always go through `pavaKktCheck` (which enforces exact lengths). -/
private def pavaPrefixScan : Nat → Int → List Int → List Int → List Int → Bool
  | 0, acc, _, _, _ => decide (acc = 0)
  | 1, acc, w, y, f =>
    let wi := w.headD 0
    let yi := y.headD 0
    let fi := f.headD 0
    let acc' := acc + wi * (fi - yi)
    decide (0 ≤ wi) && decide (acc' ≤ 0) && decide (acc' = 0)
  | k + 2, acc, w, y, f =>
    let wi := w.headD 0
    let yi := y.headD 0
    let fi := f.headD 0
    let fNext := f.tail.headD 0
    let acc' := acc + wi * (fi - yi)
    decide (0 ≤ wi) &&
    decide (fi ≤ fNext) &&
    decide (acc' ≤ 0) &&
    (!(decide (fi < fNext)) || decide (acc' = 0)) &&
    pavaPrefixScan (k + 1) acc' w.tail y.tail f.tail

/-- O(n) structural-traversal executable KKT checker for PAVA isotonic regression:
    0. Exact lengths `w.length = n`, `y.length = n`, `f.length = n` (rejects silent zero-padding);
    1. `w_i ≥ 0` for all `i < n` and `f` is non-decreasing;
    2. Total weighted residual sum `S_n = 0`;
    3. Dual prefix feasibility: `∀ k < n, S_{k+1} ≤ 0`;
    4. Complementary slackness: `∀ k, k + 1 < n → f_k < f_{k+1} → S_{k+1} = 0`. -/
def pavaKktCheck (n : Nat) (w y f : List Int) : Bool :=
  decide (w.length = n) && decide (y.length = n) && decide (f.length = n) &&
  pavaPrefixScan n 0 w y f

private theorem pavaPrefixScan_sound : ∀ (n : Nat) (acc : Int) (w y f : List Int),
    pavaPrefixScan n acc w y f = true →
    (∀ i, i < n → 0 ≤ vecGet w i) ∧
    (∀ i, i + 1 < n → vecGet f i ≤ vecGet f (i + 1)) ∧
    acc + rangeSum n (fun i => vecGet w i * (vecGet f i - vecGet y i)) = 0 ∧
    (∀ k, k < n → acc + rangeSum (k + 1) (fun i => vecGet w i * (vecGet f i - vecGet y i)) ≤ 0) ∧
    (∀ k, k + 1 < n → vecGet f k < vecGet f (k + 1) →
      acc + rangeSum (k + 1) (fun i => vecGet w i * (vecGet f i - vecGet y i)) = 0)
  | 0, acc, _, _, _, h => by
    unfold pavaPrefixScan at h
    exact ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi),
           fun _ hi => False.elim (Nat.not_lt_zero _ hi),
           by simp only [rangeSum, Int.add_zero]; exact of_decide_eq_true h,
           fun _ hk => False.elim (Nat.not_lt_zero _ hk),
           fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | 1, acc, w, y, f, h => by
    unfold pavaPrefixScan at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [vecGet_headD w, vecGet_headD y, vecGet_headD f] at h
    refine ⟨?_, fun _ hi => False.elim (by omega), ?_, ?_, fun _ hk => False.elim (by omega)⟩
    · intro i hi
      have : i = 0 := by omega
      subst this; exact of_decide_eq_true h.1.1
    · simp only [rangeSum, Int.zero_add]; exact of_decide_eq_true h.2
    · intro k hk
      have : k = 0 := by omega
      subst this; simp only [rangeSum, Int.zero_add]; exact of_decide_eq_true h.1.2
  | k + 2, acc, w, y, f, h => by
    unfold pavaPrefixScan at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [vecGet_headD w, vecGet_headD y, vecGet_headD f, vecGet_headD f.tail, vecGet_tail f 0] at h
    have hrec := pavaPrefixScan_sound (k + 1)
      (acc + vecGet w 0 * (vecGet f 0 - vecGet y 0)) w.tail y.tail f.tail h.2
    rcases hrec with ⟨hw_rec, hf_rec, hsum_rec, hpref_rec, hcs_rec⟩
    have hsum_congr : ∀ m,
        rangeSum m (fun i => vecGet w.tail i * (vecGet f.tail i - vecGet y.tail i)) =
        rangeSum m (fun i => vecGet w (i + 1) * (vecGet f (i + 1) - vecGet y (i + 1))) := by
      intro m; apply rangeSum_congr; intro i _; rw [vecGet_tail w i, vecGet_tail f i, vecGet_tail y i]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact of_decide_eq_true h.1.1.1.1
      | succ j => rw [← vecGet_tail w j]; exact hw_rec j (by omega)
    · intro i hi
      cases i with
      | zero => exact of_decide_eq_true h.1.1.1.2
      | succ j => rw [← vecGet_tail f j, ← vecGet_tail f (j + 1)]; exact hf_rec j (by omega)
    · rw [rangeSum_succ_head (k + 1), ← Int.add_assoc, ← hsum_congr (k + 1)]
      exact hsum_rec
    · intro j hj
      cases j with
      | zero =>
        simp only [rangeSum, Int.zero_add]; exact of_decide_eq_true h.1.1.2
      | succ m =>
        rw [rangeSum_succ_head (m + 1), ← Int.add_assoc, ← hsum_congr (m + 1)]
        exact hpref_rec m (by omega)
    · intro j hj hlt
      cases j with
      | zero =>
        simp only [rangeSum, Int.zero_add]
        have h0 := h.1.2
        rw [Bool.or_eq_true, decide_eq_true hlt] at h0
        rcases h0 with hf | heq
        · exact Bool.noConfusion hf
        · exact of_decide_eq_true heq
      | succ m =>
        rw [rangeSum_succ_head (m + 1), ← Int.add_assoc, ← hsum_congr (m + 1)]
        rw [← vecGet_tail f m, ← vecGet_tail f (m + 1)] at hlt
        exact hcs_rec m (by omega) hlt

/-- Abel summation by parts:
    `∑_{i < k} r_i * d_i = (∑_{i < k} r_i) * d_{k-1} - ∑_{j < k-1} (∑_{i < j+1} r_i) * (d_{j+1} - d_j)`. -/
private theorem abel_sum_by_parts : ∀ (k : Nat) (r d : Nat → Int),
    rangeSum (k + 1) (fun i => r i * d i) =
      rangeSum (k + 1) r * d k -
      rangeSum k (fun j => rangeSum (j + 1) r * (d (j + 1) - d j))
  | 0, r, d => by
    simp only [rangeSum, Int.zero_add]
    omega
  | m + 1, r, d => by
    have hih := abel_sum_by_parts m r d
    simp only [rangeSum] at hih ⊢
    rw [hih, Int.mul_sub, Int.add_mul (rangeSum m r + r m) (r (m + 1))]
    omega

/-- Scaled weighted squared loss for rational function `g / D : Nat → ℚ`:
    `weightedSqLossRat(D, g) = ∑_i w_i (g_i - D · y_i)²`. -/
def weightedSqLossRat (n : Nat) (w y : List Int) (D : Int) (g : Nat → Int) : Int :=
  rangeSum n (fun i =>
    let d := g i - D * vecGet y i
    vecGet w i * (d * d))

/-- Rational-domain (`ℚⁿ`) PAVA Global Optimality over ALL rational non-decreasing functions `g / D`. -/
def PavaGlobalOptRat (n : Nat) (w y f : List Int) : Prop :=
  IsNonDecreasing n f ∧
  ∀ (D : Int) (g : Nat → Int), 0 < D →
    (∀ i j, i ≤ j → j < n → g i ≤ g j) →
    D * D * weightedSqLoss n w y (vecGet f) ≤ weightedSqLossRat n w y D g

/-- Soundness Theorem for rational-domain (`ℚⁿ`) PAVA Global Optimality. -/
theorem pava_global_opt_sound_rat (n : Nat) (w y f : List Int)
    (h : pavaKktCheck n w y f = true) :
    PavaGlobalOptRat n w y f := by
  unfold pavaKktCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hflen : f.length = n := of_decide_eq_true h.1.2
  rcases pavaPrefixScan_sound n 0 w y f h.2 with ⟨hw_nn, hf_step, hsum0, hpref0, hcs0⟩
  have hf_mono : IsNonDecreasing n f := by
    refine ⟨Nat.le_of_eq hflen.symm, fun i j hij hj => ?_⟩
    induction j with
    | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hij
      rw [this]; exact Int.le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hij with heq | hlt
      · rw [heq]; exact Int.le_refl _
      · exact Int.le_trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hj)) (hf_step k hj)
  have hsum_zero : rangeSum n (fun i => vecGet w i * (vecGet f i - vecGet y i)) = 0 := by
    rw [Int.zero_add] at hsum0; exact hsum0
  have hpref_np : ∀ k, k < n →
      rangeSum (k + 1) (fun i => vecGet w i * (vecGet f i - vecGet y i)) ≤ 0 := fun k hk => by
    have := hpref0 k hk; rw [Int.zero_add] at this; exact this
  have hcs : ∀ k, k + 1 < n → vecGet f k < vecGet f (k + 1) →
      rangeSum (k + 1) (fun i => vecGet w i * (vecGet f i - vecGet y i)) = 0 := fun k hk hlt => by
    have := hcs0 k hk hlt; rw [Int.zero_add] at this; exact this
  refine ⟨hf_mono, fun D g hD hg_mono => ?_⟩
  cases n with
  | zero =>
    unfold weightedSqLoss weightedSqLossRat; simp only [rangeSum, Int.mul_zero]; exact Int.le_refl 0
  | succ m =>
    have hexpand :
        weightedSqLossRat (m + 1) w y D g =
        D * D * weightedSqLoss (m + 1) w y (vecGet f) +
        rangeSum (m + 1) (fun i => vecGet w i * ((g i - D * vecGet f i) * (g i - D * vecGet f i))) +
        2 * D * rangeSum (m + 1) (fun i =>
          (vecGet w i * (vecGet f i - vecGet y i)) * (g i - D * vecGet f i)) := by
      unfold weightedSqLossRat weightedSqLoss
      rw [← rangeSum_mul_left, ← rangeSum_mul_left, ← rangeSum_add, ← rangeSum_add]
      apply rangeSum_congr; intro i _
      have hsplit : g i - D * vecGet y i = D * (vecGet f i - vecGet y i) + (g i - D * vecGet f i) := by
        rw [Int.mul_sub]; omega
      dsimp only
      rw [hsplit]
      have hsq : ∀ (a b : Int), (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
        intro a b; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
      rw [hsq, Int.mul_add, Int.mul_add]
      have h1 : vecGet w i * (D * (vecGet f i - vecGet y i) * (D * (vecGet f i - vecGet y i))) =
          D * D * (vecGet w i * ((vecGet f i - vecGet y i) * (vecGet f i - vecGet y i))) := by
        calc
          vecGet w i * (D * (vecGet f i - vecGet y i) * (D * (vecGet f i - vecGet y i)))
              = vecGet w i * (D * D * ((vecGet f i - vecGet y i) * (vecGet f i - vecGet y i))) := by
                  congr 1
                  rw [Int.mul_assoc D, Int.mul_left_comm (vecGet f i - vecGet y i) D, ← Int.mul_assoc D]
          _ = D * D * (vecGet w i * ((vecGet f i - vecGet y i) * (vecGet f i - vecGet y i))) := by
                  rw [Int.mul_left_comm]
      have h2 : vecGet w i * (2 * (D * (vecGet f i - vecGet y i) * (g i - D * vecGet f i))) =
          2 * D * (vecGet w i * (vecGet f i - vecGet y i) * (g i - D * vecGet f i)) := by
        calc
          vecGet w i * (2 * (D * (vecGet f i - vecGet y i) * (g i - D * vecGet f i)))
              = 2 * (vecGet w i * (D * ((vecGet f i - vecGet y i) * (g i - D * vecGet f i)))) := by
                  rw [Int.mul_left_comm, Int.mul_assoc D]
          _ = 2 * (D * (vecGet w i * ((vecGet f i - vecGet y i) * (g i - D * vecGet f i)))) := by
                  rw [Int.mul_left_comm (vecGet w i) D]
          _ = 2 * D * (vecGet w i * (vecGet f i - vecGet y i) * (g i - D * vecGet f i)) := by
                  rw [← Int.mul_assoc 2 D, Int.mul_assoc (vecGet w i)]
      rw [h1, h2]
    have hcross_nn :
        0 ≤ rangeSum (m + 1) (fun i =>
          (vecGet w i * (vecGet f i - vecGet y i)) * (g i - D * vecGet f i)) := by
      have habel := abel_sum_by_parts m
        (fun i => vecGet w i * (vecGet f i - vecGet y i))
        (fun i => g i - D * vecGet f i)
      rw [habel, hsum_zero, Int.zero_mul, Int.zero_sub]
      have hnp : rangeSum m (fun j =>
          rangeSum (j + 1) (fun i => vecGet w i * (vecGet f i - vecGet y i)) *
          ((g (j + 1) - D * vecGet f (j + 1)) - (g j - D * vecGet f j))) ≤ 0 := by
        apply rangeSum_nonpos; intro j hj
        have hfle : vecGet f j ≤ vecGet f (j + 1) := hf_mono.2 j (j + 1) (Nat.le_succ j) (by omega)
        have hgle : g j ≤ g (j + 1) := hg_mono j (j + 1) (Nat.le_succ j) (by omega)
        by_cases hflt : vecGet f j < vecGet f (j + 1)
        · have hs0 := hcs j (by omega) hflt
          rw [hs0, Int.zero_mul]; exact Int.le_refl 0
        · have hfeq : vecGet f j = vecGet f (j + 1) := by omega
          rw [hfeq]
          have hdiff_nn : 0 ≤ (g (j + 1) - D * vecGet f (j + 1)) - (g j - D * vecGet f (j + 1)) := by omega
          have hs_np := hpref_np j (by omega)
          have hpos := Int.mul_nonneg (show 0 ≤ -rangeSum (j + 1) (fun i => vecGet w i * (vecGet f i - vecGet y i)) by omega) hdiff_nn
          rw [Int.neg_mul] at hpos
          omega
      omega
    have hsq_nn : 0 ≤ rangeSum (m + 1) (fun i =>
        vecGet w i * ((g i - D * vecGet f i) * (g i - D * vecGet f i))) :=
      rangeSum_nonneg (m + 1) _ (fun i hi => Int.mul_nonneg (hw_nn i hi) (int_sq_nonneg _))
    have h2D_cross : 0 ≤ 2 * D * rangeSum (m + 1) (fun i =>
        (vecGet w i * (vecGet f i - vecGet y i)) * (g i - D * vecGet f i)) :=
      Int.mul_nonneg (by omega) hcross_nn
    omega

/-- Soundness Theorem for integer-domain PAVA Global Optimality
    (direct `D = 1` specialization of `pava_global_opt_sound_rat`). -/
theorem pava_global_opt_sound (n : Nat) (w y f : List Int)
    (h : pavaKktCheck n w y f = true) :
    PavaGlobalOpt n w y f := by
  have hrat := pava_global_opt_sound_rat n w y f h
  refine ⟨hrat.1, fun g hg_mono => ?_⟩
  have h1 := hrat.2 1 g (by omega) hg_mono
  have hlhs : (1 : Int) * 1 * weightedSqLoss n w y (vecGet f) = weightedSqLoss n w y (vecGet f) := by
    rw [Int.one_mul, Int.one_mul]
  have hrhs : weightedSqLossRat n w y 1 g = weightedSqLoss n w y g := by
    unfold weightedSqLossRat weightedSqLoss
    apply rangeSum_congr; intro i _
    dsimp only; rw [Int.one_mul]
  rw [hlhs, hrhs] at h1
  exact h1

end WorldFold.ConformalPava
