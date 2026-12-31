import WorldFold.Basic
import WorldFold.OrderMono

/-!
  `WorldFold.StatsRisk` — Soundness theorems for:
  1. Benjamini-Hochberg FDR exact cross-multiplied monotone envelope (`bh_fdr_sound`, O(m) checker).
  2. Min-CVaR Rockafellar-Uryasev LP Dual Global Lower Bound (`min_cvar_dual_sound`, `min_cvar_dual_scaled_sound`).
-/

namespace WorldFold.StatsRisk

open WorldFold.OrderMono

/-! ### 1. Benjamini-Hochberg FDR Exact Cross-Multiplied Tightness -/

/-- Exact cross-multiplied Benjamini-Hochberg FDR specification (`Prop`) over scaled integers
    (where `scale > 0` represents `1.0`, zero floating-point division; `m = 0` holds vacuously;
    certifies the integer floor BH envelope, not statistical FDR ≤ α):
    1. Sorted `p` is non-decreasing and in `[0, scale]`;
    2. Adjusted `q` is non-decreasing and in `[0, scale]`;
    3. Upper envelope: for every `i ≤ j < m`, `(j + 1) * q[i] ≤ m * p[j]`;
    4. Tightness: for every `i < m`, either `q[i] = scale` or there exists `j ≥ i`
       achieving the exact BH bound `(j + 1) * q[i] ≤ m * p[j] ∧ m * p[j] < (j + 1) * (q[i] + 1)`. -/
def BhFdrSpec (m : Nat) (scale : Int) (pSorted qSorted : List Int) : Prop :=
  0 < scale ∧
  IsNonDecreasing m pSorted ∧
  IsNonDecreasing m qSorted ∧
  (∀ i, i < m → 0 ≤ vecGet pSorted i ∧ vecGet pSorted i ≤ scale) ∧
  (∀ i, i < m → 0 ≤ vecGet qSorted i ∧ vecGet qSorted i ≤ scale) ∧
  (∀ i j, i ≤ j → j < m → ((j + 1 : Nat) : Int) * vecGet qSorted i ≤ (m : Int) * vecGet pSorted j) ∧
  (∀ i, i < m →
    vecGet qSorted i = scale ∨
    ∃ j, i ≤ j ∧ j < m ∧
      (m : Int) * vecGet pSorted j < ((j + 1 : Nat) : Int) * (vecGet qSorted i + 1))

/-- Structural O(m) single-pass checker for BH-FDR bounds, diagonal upper envelope, and
    exact suffix tightness (reduces `bhFdrCheck` from O(m³) to O(m)). -/
private def bhFdrSteps (m : Nat) (scale : Int) : Nat → Nat → List Int → List Int → Bool
  | _, 0, _, _ => true
  | idx, 1, p, q =>
    let pi := p.headD 0
    let qi := q.headD 0
    decide (0 ≤ pi) && decide (pi ≤ scale) &&
    decide (0 ≤ qi) && decide (qi ≤ scale) &&
    decide (((idx + 1 : Nat) : Int) * qi ≤ (m : Int) * pi) &&
    (decide (qi = scale) || decide ((m : Int) * pi < ((idx + 1 : Nat) : Int) * (qi + 1)))
  | idx, k + 2, p, q =>
    let pi := p.headD 0
    let qi := q.headD 0
    let qNext := q.tail.headD 0
    decide (0 ≤ pi) && decide (pi ≤ scale) &&
    decide (0 ≤ qi) && decide (qi ≤ scale) &&
    decide (((idx + 1 : Nat) : Int) * qi ≤ (m : Int) * pi) &&
    (decide (qi = scale) ||
     decide ((m : Int) * pi < ((idx + 1 : Nat) : Int) * (qi + 1)) ||
     decide (qi = qNext)) &&
    bhFdrSteps m scale (idx + 1) (k + 1) p.tail q.tail

private theorem bhFdrSteps_sound (m : Nat) (scale : Int) :
    ∀ (rem idx : Nat) (p q : List Int),
    bhFdrSteps m scale idx rem p q = true →
    (∀ i, i < rem → 0 ≤ vecGet p i ∧ vecGet p i ≤ scale) ∧
    (∀ i, i < rem → 0 ≤ vecGet q i ∧ vecGet q i ≤ scale) ∧
    (∀ i, i < rem → ((idx + i + 1 : Nat) : Int) * vecGet q i ≤ (m : Int) * vecGet p i) ∧
    (∀ i, i < rem →
      vecGet q i = scale ∨
      ∃ j, i ≤ j ∧ j < rem ∧
        (m : Int) * vecGet p j < ((idx + j + 1 : Nat) : Int) * (vecGet q i + 1))
  | 0, _, _, _, _ =>
    ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi),
     fun _ hi => False.elim (Nat.not_lt_zero _ hi),
     fun _ hi => False.elim (Nat.not_lt_zero _ hi),
     fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | 1, idx, p, q, h => by
    unfold bhFdrSteps at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true] at h
    rw [vecGet_headD p, vecGet_headD q] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi; have hi0 : i = 0 := by omega
      subst hi0; exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.2⟩
    · intro i hi; have hi0 : i = 0 := by omega
      subst hi0; exact ⟨of_decide_eq_true h.1.1.1.2, of_decide_eq_true h.1.1.2⟩
    · intro i hi; have hi0 : i = 0 := by omega
      subst hi0; exact of_decide_eq_true h.1.2
    · intro i hi; have hi0 : i = 0 := by omega
      subst hi0
      rw [Bool.or_eq_true] at h
      rcases h.2 with hsc | hlt
      · exact Or.inl (of_decide_eq_true hsc)
      · exact Or.inr ⟨0, Nat.le_refl 0, by omega, of_decide_eq_true hlt⟩
  | k + 2, idx, p, q, h => by
    unfold bhFdrSteps at h
    dsimp only at h
    simp only [Bool.and_eq_true, and_assoc] at h
    rw [vecGet_headD p, vecGet_headD q, vecGet_headD q.tail, vecGet_tail q 0] at h
    rcases h with ⟨hp0, hp1, hq0, hq1, hdiag0, htight0, htail⟩
    rcases bhFdrSteps_sound m scale (k + 1) (idx + 1) p.tail q.tail htail with
      ⟨hp_rec, hq_rec, hdiag_rec, htight_rec⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨of_decide_eq_true hp0, of_decide_eq_true hp1⟩
      | succ r => rw [← vecGet_tail p r]; exact hp_rec r (by omega)
    · intro i hi
      cases i with
      | zero => exact ⟨of_decide_eq_true hq0, of_decide_eq_true hq1⟩
      | succ r => rw [← vecGet_tail q r]; exact hq_rec r (by omega)
    · intro i hi
      cases i with
      | zero => exact of_decide_eq_true hdiag0
      | succ r =>
        have hr := hdiag_rec r (by omega)
        rw [vecGet_tail p r, vecGet_tail q r] at hr
        have hidx : idx + 1 + r + 1 = idx + (r + 1) + 1 := by omega
        rw [hidx] at hr; exact hr
    · intro i hi
      cases i with
      | zero =>
        have ht := htight0
        rw [Bool.or_eq_true, Bool.or_eq_true] at ht
        rcases ht with (hsc | hlt) | hsame
        · exact Or.inl (of_decide_eq_true hsc)
        · exact Or.inr ⟨0, Nat.le_refl 0, by omega, of_decide_eq_true hlt⟩
        · have heq : vecGet q 0 = vecGet q 1 := of_decide_eq_true hsame
          rcases htight_rec 0 (Nat.zero_lt_succ k) with hsc1 | ⟨j, _, hjk, hlt1⟩
          · rw [vecGet_tail q 0] at hsc1; exact Or.inl (heq.trans hsc1)
          · rw [vecGet_tail p j, vecGet_tail q 0] at hlt1
            have hidx : idx + 1 + j + 1 = idx + (j + 1) + 1 := by omega
            rw [hidx, ← heq] at hlt1
            exact Or.inr ⟨j + 1, Nat.zero_le _, Nat.succ_lt_succ hjk, hlt1⟩
      | succ r =>
        rcases htight_rec r (by omega) with hsc1 | ⟨j, hrj, hjk, hlt1⟩
        · rw [vecGet_tail q r] at hsc1; exact Or.inl hsc1
        · rw [vecGet_tail p j, vecGet_tail q r] at hlt1
          have hidx : idx + 1 + j + 1 = idx + (j + 1) + 1 := by omega
          rw [hidx] at hlt1
          exact Or.inr ⟨j + 1, Nat.succ_le_succ hrj, Nat.succ_lt_succ hjk, hlt1⟩

/-- Executable O(m) structural-traversal checker for Benjamini-Hochberg FDR exact cross-multiplied tightness. -/
def bhFdrCheck (m : Nat) (scale : Int) (pSorted qSorted : List Int) : Bool :=
  decide (0 < scale) &&
  isNonDecreasingCheck m pSorted &&
  isNonDecreasingCheck m qSorted &&
  bhFdrSteps m scale 0 m pSorted qSorted

/-- Soundness Theorem for Benjamini-Hochberg FDR. -/
theorem bh_fdr_sound (m : Nat) (scale : Int) (pSorted qSorted : List Int)
    (h : bhFdrCheck m scale pSorted qSorted = true) :
    BhFdrSpec m scale pSorted qSorted := by
  unfold bhFdrCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hs : 0 < scale := of_decide_eq_true h.1.1.1
  have hp_mono := isNonDecreasing_sound m pSorted h.1.1.2
  have hq_mono := isNonDecreasing_sound m qSorted h.1.2
  rcases bhFdrSteps_sound m scale m 0 pSorted qSorted h.2 with
    ⟨hp_bnd, hq_bnd, hdiag0, htight0⟩
  have hdiag : ∀ j, j < m → ((j + 1 : Nat) : Int) * vecGet qSorted j ≤ (m : Int) * vecGet pSorted j := by
    intro j hj
    have hd := hdiag0 j hj
    simpa [Nat.zero_add] using hd
  have hupper : ∀ i j, i ≤ j → j < m →
      ((j + 1 : Nat) : Int) * vecGet qSorted i ≤ (m : Int) * vecGet pSorted j := by
    intro i j hij hj
    have hqle : vecGet qSorted i ≤ vecGet qSorted j := hq_mono.2 i j hij hj
    have hpos : (0 : Int) ≤ ((j + 1 : Nat) : Int) := by omega
    have hmul : ((j + 1 : Nat) : Int) * vecGet qSorted i ≤ ((j + 1 : Nat) : Int) * vecGet qSorted j := by
      have hnn := Int.mul_nonneg hpos (show (0 : Int) ≤ vecGet qSorted j - vecGet qSorted i by omega)
      rw [Int.mul_sub] at hnn
      omega
    exact Int.le_trans hmul (hdiag j hj)
  have htight : ∀ i, i < m →
      vecGet qSorted i = scale ∨
      ∃ j, i ≤ j ∧ j < m ∧
        (m : Int) * vecGet pSorted j < ((j + 1 : Nat) : Int) * (vecGet qSorted i + 1) := by
    intro i hi
    rcases htight0 i hi with hsc | ⟨j, hij, hjm, hlt⟩
    · exact Or.inl hsc
    · exact Or.inr ⟨j, hij, hjm, by simpa [Nat.zero_add] using hlt⟩
  exact ⟨hs, hp_mono, hq_mono, hp_bnd, hq_bnd, hupper, htight⟩

/-! ### 2. Min-CVaR Rockafellar-Uryasev LP Dual Global Lower Bound -/

/-- Rockafellar-Uryasev scaled empirical CVaR objective `denom · η + ∑_{t < T} u_t`
    where `denom > 0` represents `T · (1 - α)` in scaled integer units. -/
def cvarPrimalObj (T : Nat) (denom η : Int) (u : Nat → Int) : Int :=
  denom * η + rangeSum T u

/-- Feasibility of integer portfolio `(w, η, u)` for empirical CVaR minimization over `T × n` return matrix `R`:
    `w ≥ 0`, `∑_i w_i = budget`, `u ≥ 0`, and `u_t + η + (R w)_t ≥ 0` for all `t < T`. -/
def IsCvarFeasible (T n : Nat) (R : List (List Int)) (budget : Int)
    (w : Nat → Int) (η : Int) (u : Nat → Int) : Prop :=
  (∀ i, i < n → 0 ≤ w i) ∧
  rangeSum n w = budget ∧
  (∀ t, t < T → 0 ≤ u t) ∧
  (∀ t, t < T → 0 ≤ u t + η + rangeSum n (fun i => matGet R t i * w i))

/-- Genuine Min-CVaR Global Lower Bound (`Prop`):
    Non-degenerate parameters `0 < denom`, `0 < T`, `0 < n`, and
    `budget * gamma ≤ cvarPrimalObj(w, η, u)` (i.e. `CVaR ≥ budget * gamma / denom`) for EVERY
    feasible integer portfolio `(w, η, u)`.
    Note: when `budget < 0`, `IsCvarFeasible` is empty and the lower bound holds vacuously;
    callers should ensure `0 ≤ budget`. -/
def MinCvarLowerBound (T n : Nat) (R : List (List Int)) (denom budget gamma : Int) : Prop :=
  0 < denom ∧ 0 < T ∧ 0 < n ∧
  ∀ (w : Nat → Int) (η : Int) (u : Nat → Int),
    IsCvarFeasible T n R budget w η u →
    budget * gamma ≤ cvarPrimalObj T denom η u

/-- Generalized scaled Rockafellar-Uryasev CVaR objective `denom * η + lamScale * ∑_{t < T} u_t`
    supporting fractional dual weights `lam_t / lamScale ∈ [0, 1]` (needed when `T(1-α)` is non-integer). -/
def cvarPrimalObjScaled (T : Nat) (denom lamScale η : Int) (u : Nat → Int) : Int :=
  denom * η + lamScale * rangeSum T u

/-- Generalized Min-CVaR Global Lower Bound (`Prop`) for fractional dual weights `lam_t / lamScale ∈ [0, 1]`.
    Note: when `budget < 0`, `IsCvarFeasible` is empty (vacuously true); callers should ensure `0 ≤ budget`. -/
def MinCvarLowerBoundScaled (T n : Nat) (R : List (List Int)) (denom lamScale budget gamma : Int) : Prop :=
  0 < denom ∧ 0 < lamScale ∧ 0 < T ∧ 0 < n ∧
  ∀ (w : Nat → Int) (η : Int) (u : Nat → Int),
    IsCvarFeasible T n R budget w η u →
    budget * gamma ≤ cvarPrimalObjScaled T denom lamScale η u

/-- Executable checker for fractional Rockafellar-Uryasev LP dual witness `(lam, gamma)` with
    `0 ≤ lam[t] ≤ lamScale` and exact input shape checks (rejects silent zero-padding). -/
def minCvarDualScaledCheck (T n : Nat) (R : List (List Int))
    (denom lamScale gamma : Int) (lam : List Int) : Bool :=
  matShapeCheck R T n &&
  vecShapeCheck lam T &&
  decide (0 < denom) && decide (0 < lamScale) && decide (0 < T) && decide (0 < n) &&
  rangeAll T (fun t => decide (0 ≤ vecGet lam t) && decide (vecGet lam t ≤ lamScale)) &&
  decide (rangeSum T (vecGet lam) = denom) &&
  rangeAll n (fun i =>
    decide (gamma ≤ rangeSum T (fun t => vecGet lam t * (-matGet R t i))))

/-- Executable checker for Rockafellar-Uryasev LP dual witness `(lam, gamma)` (`lamScale = 1` specialization). -/
def minCvarDualCheck (T n : Nat) (R : List (List Int)) (denom gamma : Int) (lam : List Int) : Bool :=
  minCvarDualScaledCheck T n R denom 1 gamma lam

/-- Soundness Theorem for fractional-dual Min-CVaR Lower Bound. -/
theorem min_cvar_dual_scaled_sound (T n : Nat) (R : List (List Int))
    (denom lamScale budget gamma : Int) (lam : List Int)
    (h : minCvarDualScaledCheck T n R denom lamScale gamma lam = true) :
    MinCvarLowerBoundScaled T n R denom lamScale budget gamma := by
  unfold minCvarDualScaledCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, _, hdenom0, hls0, hT0, hn0, hlamBnd, hlamSum, hdualChk⟩
  have hdenom : 0 < denom := of_decide_eq_true hdenom0
  have hls : 0 < lamScale := of_decide_eq_true hls0
  have hT : 0 < T := of_decide_eq_true hT0
  have hn : 0 < n := of_decide_eq_true hn0
  have hlam_bnd : ∀ t, t < T → 0 ≤ vecGet lam t ∧ vecGet lam t ≤ lamScale := by
    intro t ht
    have h1 := rangeAll_sound T _ hlamBnd t ht
    rw [Bool.and_eq_true] at h1
    exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩
  have hlam_sum : rangeSum T (vecGet lam) = denom := of_decide_eq_true hlamSum
  have hdual_i : ∀ i, i < n → gamma ≤ rangeSum T (fun t => vecGet lam t * (-matGet R t i)) :=
    fun i hi => of_decide_eq_true (rangeAll_sound n _ hdualChk i hi)
  refine ⟨hdenom, hls, hT, hn, ?_⟩
  intro w η u ⟨hw_nn, hw_sum, hu_nn, hloss⟩
  have hstep1 : budget * gamma ≤
      rangeSum n (fun i => w i * rangeSum T (fun t => vecGet lam t * (-matGet R t i))) := by
    rw [← hw_sum, ← rangeSum_mul_right]
    apply rangeSum_le_rangeSum; intro i hi
    have hnn := Int.mul_nonneg (hw_nn i hi)
      (show 0 ≤ rangeSum T (fun t => vecGet lam t * (-matGet R t i)) - gamma by
        have := hdual_i i hi; omega)
    rw [Int.mul_sub] at hnn
    omega
  have hswap :
      rangeSum n (fun i => w i * rangeSum T (fun t => vecGet lam t * (-matGet R t i))) =
      rangeSum T (fun t => vecGet lam t * (-rangeSum n (fun i => matGet R t i * w i))) := by
    have h1 :
        rangeSum n (fun i => w i * rangeSum T (fun t => vecGet lam t * (-matGet R t i))) =
        rangeSum n (fun i => rangeSum T (fun t => vecGet lam t * (-(matGet R t i * w i)))) := by
      apply rangeSum_congr; intro i _
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro t _
      calc
        w i * (vecGet lam t * -matGet R t i)
            = vecGet lam t * (w i * -matGet R t i) := by
                rw [← Int.mul_assoc, Int.mul_comm (w i) (vecGet lam t), Int.mul_assoc]
        _ = vecGet lam t * -(matGet R t i * w i) := by
              rw [Int.mul_neg, Int.mul_comm (w i) (matGet R t i)]
    rw [h1, rangeSum_swap n T]
    apply rangeSum_congr; intro t _
    have hneg_sum : ∀ k, rangeSum k (fun i => -(matGet R t i * w i)) = -rangeSum k (fun i => matGet R t i * w i) := by
      intro k
      induction k with
      | zero => simp [rangeSum]
      | succ r ih => simp only [rangeSum, ih]; omega
    rw [← hneg_sum n, ← rangeSum_mul_left]
  have hstep3 :
      rangeSum T (fun t => vecGet lam t * (-rangeSum n (fun i => matGet R t i * w i))) ≤
      rangeSum T (fun t => lamScale * u t + vecGet lam t * η) := by
    apply rangeSum_le_rangeSum; intro t ht
    have hlt := hloss t ht
    have hlb := hlam_bnd t ht
    have h1 : vecGet lam t * (-rangeSum n (fun i => matGet R t i * w i)) ≤ vecGet lam t * (u t + η) := by
      have hnn := Int.mul_nonneg hlb.1
        (show 0 ≤ (u t + η) - (-rangeSum n (fun i => matGet R t i * w i)) by omega)
      rw [Int.mul_sub] at hnn
      omega
    have h2 : vecGet lam t * u t ≤ lamScale * u t := by
      have hnn := Int.mul_nonneg (show 0 ≤ lamScale - vecGet lam t by omega) (hu_nn t ht)
      rw [Int.sub_mul] at hnn
      omega
    rw [Int.mul_add] at h1
    omega
  have hstep4 : rangeSum T (fun t => lamScale * u t + vecGet lam t * η) =
      cvarPrimalObjScaled T denom lamScale η u := by
    unfold cvarPrimalObjScaled
    rw [rangeSum_add, rangeSum_mul_left, rangeSum_mul_right, hlam_sum]
    omega
  rw [hswap] at hstep1
  omega

/-- Soundness Theorem:
    `minCvarDualCheck = true → MinCvarLowerBound T n R denom budget gamma`
    (`lamScale = 1` specialization of `min_cvar_dual_scaled_sound`). -/
theorem min_cvar_dual_sound (T n : Nat) (R : List (List Int)) (denom budget gamma : Int) (lam : List Int)
    (h : minCvarDualCheck T n R denom gamma lam = true) :
    MinCvarLowerBound T n R denom budget gamma := by
  rcases min_cvar_dual_scaled_sound T n R denom 1 budget gamma lam h with
    ⟨hdenom, _, hT, hn, hbound⟩
  refine ⟨hdenom, hT, hn, fun w η u hfeas => ?_⟩
  have h1 := hbound w η u hfeas
  unfold cvarPrimalObjScaled at h1
  unfold cvarPrimalObj
  rw [Int.one_mul] at h1
  exact h1

end WorldFold.StatsRisk
