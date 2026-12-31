import WorldFold.Basic
import WorldFold.NetworkGraph

/-!
  `WorldFold.CausalPit` — Soundness theorems for temporal causality & econometrics:
  1. Dual-Clock Point-in-Time (PIT) Zero Look-Ahead Barrier (`pit_barrier_sound`):
     Enforces `s_k + H_k ≤ a_k` (`horizon` = publication/label observation delay) and proves NO
     future event (`s_k + H_k > t`) can appear in `used` (given trustworthy external `availTime`).
  2. Forward Chronological Purged Split Zero Leakage (`purged_split_sound`):
     Proves `train ∩ test = ∅` and `∀ i ∈ train, ∀ j ∈ test, t_i + purgeGap < t_j`
     (forward chronological split; allows empty splits or duplicate indices).
  3. Exact Difference-in-Differences (DID) & Instrumental Variables (IV) Wald Soundness
     (`did_estimator_sound`, `iv_wald_sound`; algebraic identity / ratio receipts).
  4. Multi-Node Dual-Clock Causal Propagation Delay (`causal_propagation_sound`):
     Enforces `recvTime[i] ≤ sendTime[i]`, per-message `sendTime[u] + delay ≤ recvTime[v]`, and
     strict topological rank, proving transitive light-cone delay bounds, global non-inversion,
     and causal acyclicity (including synchronous `delay = 0` edges) over all multi-hop chains.

  Pairs with `WorldFold.GraphCausal`.
-/

namespace WorldFold.CausalPit

/-! ### 1. Dual-Clock PIT Zero Look-Ahead Barrier -/

/-- Genuine Dual-Clock PIT Zero Look-Ahead Specification (`Prop`):
    1. Every event `k < n` has `horizon[k] ≥ 0` and `eventTime[k] + horizon[k] ≤ availTime[k]`;
    2. Every selected event `k = used[idx]` satisfies `k < n` and `availTime[k] ≤ decisionTime`;
    3. Consequence (Zero Look-Ahead): NO event with `eventTime[k] + horizon[k] > decisionTime`
       appears anywhere in `used`. -/
def PitZeroLookahead (n m : Nat) (eventTime horizon availTime : List Int)
    (used : List Nat) (decisionTime : Int) : Prop :=
  used.length = m ∧
  (∀ k, k < n → 0 ≤ vecGet horizon k ∧ vecGet eventTime k + vecGet horizon k ≤ vecGet availTime k) ∧
  (∀ idx, idx < m →
    natGet used idx < n ∧
    vecGet availTime (natGet used idx) ≤ decisionTime ∧
    vecGet eventTime (natGet used idx) + vecGet horizon (natGet used idx) ≤ decisionTime) ∧
  (∀ k, k < n → decisionTime < vecGet eventTime k + vecGet horizon k →
    ∀ idx, idx < m → natGet used idx ≠ k)

/-- Executable checker for Dual-Clock PIT Zero Look-Ahead Barrier with exact length checks on
    `eventTime`, `horizon`, `availTime`, and `used` (rejects silent zero-padding). -/
def pitBarrierCheck (n m : Nat) (eventTime horizon availTime : List Int)
    (used : List Nat) (decisionTime : Int) : Bool :=
  vecShapeCheck eventTime n &&
  vecShapeCheck horizon n &&
  vecShapeCheck availTime n &&
  decide (used.length = m) &&
  rangeAll n (fun k =>
    decide (0 ≤ vecGet horizon k) &&
    decide (vecGet eventTime k + vecGet horizon k ≤ vecGet availTime k)) &&
  rangeAll m (fun idx =>
    let k := natGet used idx
    decide (k < n) && decide (vecGet availTime k ≤ decisionTime))

/-- Soundness Theorem for Dual-Clock PIT Zero Look-Ahead Barrier. -/
theorem pit_barrier_sound (n m : Nat) (eventTime horizon availTime : List Int)
    (used : List Nat) (decisionTime : Int)
    (h : pitBarrierCheck n m eventTime horizon availTime used decisionTime = true) :
    PitZeroLookahead n m eventTime horizon availTime used decisionTime := by
  unfold pitBarrierCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at h
  have hlen : used.length = m := of_decide_eq_true h.1.1.2
  have hclock : ∀ k, k < n →
      0 ≤ vecGet horizon k ∧ vecGet eventTime k + vecGet horizon k ≤ vecGet availTime k := by
    intro k hk
    have h1 := rangeAll_sound n _ h.1.2 k hk
    rw [Bool.and_eq_true] at h1
    exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩
  have hused : ∀ idx, idx < m →
      natGet used idx < n ∧
      vecGet availTime (natGet used idx) ≤ decisionTime ∧
      vecGet eventTime (natGet used idx) + vecGet horizon (natGet used idx) ≤ decisionTime := by
    intro idx hidx
    have h1 := rangeAll_sound m _ h.2 idx hidx
    rw [Bool.and_eq_true] at h1
    have hkn : natGet used idx < n := of_decide_eq_true h1.1
    have hav : vecGet availTime (natGet used idx) ≤ decisionTime := of_decide_eq_true h1.2
    have hck := (hclock (natGet used idx) hkn).2
    exact ⟨hkn, hav, Int.le_trans hck hav⟩
  refine ⟨hlen, hclock, hused, ?_⟩
  intro k _ hfuture idx hidx heq
  have hle := (hused idx hidx).2.2
  rw [heq] at hle
  omega

/-! ### 2. Forward Chronological Purged Split Zero Leakage -/

/-- Forward Chronological Purged Time-Series Split Specification (`Prop`):
    1. All train and test indices are in bounds `< n`;
    2. `purgeGap ≥ 0` and every `(train[i], test[j])` satisfies `t[train[i]] + purgeGap < t[test[j]]`
       (all train samples strictly precede all test samples; allows empty splits or duplicate indices);
    3. Consequence (Zero Index Overlap): `∀ i < nTrain, ∀ j < nTest, train[i] ≠ test[j]`. -/
def PurgedSplitSpec (n nTrain nTest : Nat) (timestamps : List Int)
    (trainIdx testIdx : List Nat) (purgeGap : Int) : Prop :=
  trainIdx.length = nTrain ∧
  testIdx.length = nTest ∧
  0 ≤ purgeGap ∧
  (∀ i, i < nTrain → natGet trainIdx i < n) ∧
  (∀ j, j < nTest → natGet testIdx j < n) ∧
  (∀ i j, i < nTrain → j < nTest →
    vecGet timestamps (natGet trainIdx i) + purgeGap < vecGet timestamps (natGet testIdx j)) ∧
  (∀ i j, i < nTrain → j < nTest → natGet trainIdx i ≠ natGet testIdx j)

private def maxTimeOf (timestamps : List Int) : List Nat → Int
  | [] => 0
  | [k] => vecGet timestamps k
  | k :: rest => max (vecGet timestamps k) (maxTimeOf timestamps rest)

private def minTimeOf (timestamps : List Int) : List Nat → Int
  | [] => 0
  | [k] => vecGet timestamps k
  | k :: rest => min (vecGet timestamps k) (minTimeOf timestamps rest)

private theorem le_maxTimeOf (timestamps : List Int) :
    ∀ (idx : List Nat) (i : Nat), i < idx.length →
    vecGet timestamps (natGet idx i) ≤ maxTimeOf timestamps idx
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | [k], i, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [natGet, maxTimeOf]
  | k :: k2 :: rest, i, hi => by
    cases i with
    | zero =>
      simp only [natGet, List.getD_cons_zero, maxTimeOf]
      exact Int.le_max_left _ _
    | succ j =>
      simp only [natGet, List.getD_cons_succ, maxTimeOf]
      have hrec := le_maxTimeOf timestamps (k2 :: rest) j (by simp at hi ⊢; omega)
      exact Int.le_trans hrec (Int.le_max_right _ _)

private theorem minTimeOf_le (timestamps : List Int) :
    ∀ (idx : List Nat) (j : Nat), j < idx.length →
    minTimeOf timestamps idx ≤ vecGet timestamps (natGet idx j)
  | [], _, hj => False.elim (Nat.not_lt_zero _ hj)
  | [k], j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [natGet, minTimeOf]
  | k :: k2 :: rest, j, hj => by
    cases j with
    | zero =>
      simp only [natGet, List.getD_cons_zero, minTimeOf]
      exact Int.min_le_left _ _
    | succ m =>
      simp only [natGet, List.getD_cons_succ, minTimeOf]
      have hrec := minTimeOf_le timestamps (k2 :: rest) m (by simp at hj ⊢; omega)
      exact Int.le_trans (Int.min_le_right _ _) hrec

/-- Executable checker for Forward Chronological Purged Split with exact length checks on
    `timestamps`, `trainIdx`, `testIdx`, avoiding Cartesian product via `max(train) + gap < min(test)`. -/
def purgedSplitCheck (n nTrain nTest : Nat) (timestamps : List Int)
    (trainIdx testIdx : List Nat) (purgeGap : Int) : Bool :=
  vecShapeCheck timestamps n &&
  decide (trainIdx.length = nTrain) &&
  decide (testIdx.length = nTest) &&
  decide (0 ≤ purgeGap) &&
  rangeAll nTrain (fun i => decide (natGet trainIdx i < n)) &&
  rangeAll nTest (fun j => decide (natGet testIdx j < n)) &&
  (decide (nTrain = 0) || decide (nTest = 0) ||
    decide (maxTimeOf timestamps trainIdx + purgeGap < minTimeOf timestamps testIdx))

/-- Soundness Theorem for Forward Chronological Purged Split Zero Leakage. -/
theorem purged_split_sound (n nTrain nTest : Nat) (timestamps : List Int)
    (trainIdx testIdx : List Nat) (purgeGap : Int)
    (h : purgedSplitCheck n nTrain nTest timestamps trainIdx testIdx purgeGap = true) :
    PurgedSplitSpec n nTrain nTest timestamps trainIdx testIdx purgeGap := by
  unfold purgedSplitCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, htrLen0, hteLen0, hgap0, htrAll, hteAll, hsep⟩
  have htrLen : trainIdx.length = nTrain := of_decide_eq_true htrLen0
  have hteLen : testIdx.length = nTest := of_decide_eq_true hteLen0
  have hgap : 0 ≤ purgeGap := of_decide_eq_true hgap0
  have htr : ∀ i, i < nTrain → natGet trainIdx i < n := fun i hi =>
    of_decide_eq_true (rangeAll_sound nTrain _ htrAll i hi)
  have hte : ∀ j, j < nTest → natGet testIdx j < n := fun j hj =>
    of_decide_eq_true (rangeAll_sound nTest _ hteAll j hj)
  have hstrict : ∀ i j, i < nTrain → j < nTest →
      vecGet timestamps (natGet trainIdx i) + purgeGap < vecGet timestamps (natGet testIdx j) := by
    intro i j hi hj
    rw [Bool.or_eq_true, Bool.or_eq_true] at hsep
    rcases hsep with (htr0 | hte0) | hlt
    · have : nTrain = 0 := of_decide_eq_true htr0; omega
    · have : nTest = 0 := of_decide_eq_true hte0; omega
    · have hmax := le_maxTimeOf timestamps trainIdx i (by omega)
      have hmin := minTimeOf_le timestamps testIdx j (by omega)
      have hgap_lt := of_decide_eq_true hlt
      omega
  refine ⟨htrLen, hteLen, hgap, htr, hte, hstrict, ?_⟩
  intro i j hi hj heq
  have hlt := hstrict i j hi hj
  rw [heq] at hlt
  omega

/-! ### 3. Exact DID & IV Wald Estimator Soundness -/

/-- Exact Difference-in-Differences (DID) arithmetic identity (`Prop`):
    `tauDid = (yT1 - yT0) - (yC1 - yC0)` and equivalently `yT1 = (yT0 + (yC1 - yC0)) + tauDid`
    (pure algebraic identity; statistical parallel-trends assumptions lie outside the kernel). -/
def DidEstimatorSpec (yT1 yT0 yC1 yC0 tauDid : Int) : Prop :=
  tauDid = (yT1 - yT0) - (yC1 - yC0) ∧
  yT1 = (yT0 + (yC1 - yC0)) + tauDid

def didEstimatorCheck (yT1 yT0 yC1 yC0 tauDid : Int) : Bool :=
  decide (tauDid = (yT1 - yT0) - (yC1 - yC0))

theorem did_estimator_sound (yT1 yT0 yC1 yC0 tauDid : Int)
    (h : didEstimatorCheck yT1 yT0 yC1 yC0 tauDid = true) :
    DidEstimatorSpec yT1 yT0 yC1 yC0 tauDid := by
  have heq : tauDid = (yT1 - yT0) - (yC1 - yC0) := of_decide_eq_true h
  exact ⟨heq, by omega⟩

/-- Exact Cross-Multiplied IV Wald Ratio specification (`Prop`):
    Positive scale `0 < scale`, first-stage relevance `den ≠ 0`, and exact residual bound
    `|den * betaIv - num * scale| ≤ tol` (note: `tol` is in cross-multiplied units of `|den| · scale`). -/
def IvWaldSpec (num den betaIv scale : Int) (tol : Nat) : Prop :=
  0 < scale ∧
  den ≠ 0 ∧
  -(tol : Int) ≤ den * betaIv - num * scale ∧
  den * betaIv - num * scale ≤ (tol : Int)

def ivWaldCheck (num den betaIv scale : Int) (tol : Nat) : Bool :=
  decide (0 < scale) && decide (den ≠ 0) && absDiffLe (den * betaIv) (num * scale) tol

theorem iv_wald_sound (num den betaIv scale : Int) (tol : Nat)
    (h : ivWaldCheck num den betaIv scale tol = true) :
    IvWaldSpec num den betaIv scale tol := by
  unfold ivWaldCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hres := absDiffLe_sound h.2
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, hres.1, hres.2⟩

/-! ### 4. Multi-Node Dual-Clock Causal Propagation Delay -/

/-- Genuine Multi-Node Dual-Clock Causal Propagation Specification (`Prop`):
    1. Exact lengths `VecShape sendTime n` and `VecShape recvTime n`;
    2. Local dual-clock coherence (`recvTime[i] ≤ sendTime[i]`: a node cannot emit before receiving);
    3. Per-message non-negative propagation delay (`0 ≤ d ∧ sendTime[u] + d ≤ recvTime[v]`);
    4. Transitive multi-hop light-cone bound & non-inversion over ALL non-empty message walks
       (`sendTime[u] + walkWeight walk ≤ recvTime[v]` and `sendTime[u] ≤ recvTime[v]`);
    5. Global causal acyclicity (`∀ u walk ≠ [], ¬ IsValidWalk msgs u u walk`, including `d = 0`).

    Event-graph semantics: each vertex `i < n` carries one `(recvTime[i], sendTime[i])` pair;
    physical nodes with multi-round communication are unrolled into separate event vertices. -/
def CausalPropagationSpec (n : Nat) (sendTime recvTime : List Int)
    (msgs : List NetworkGraph.WEdge) : Prop :=
  VecShape sendTime n ∧
  VecShape recvTime n ∧
  (∀ i, i < n → vecGet recvTime i ≤ vecGet sendTime i) ∧
  (∀ u v d, (u, v, d) ∈ msgs →
    u < n ∧ v < n ∧ 0 ≤ d ∧ vecGet sendTime u + d ≤ vecGet recvTime v) ∧
  (∀ u v walk, walk ≠ [] → NetworkGraph.IsValidWalk msgs u v walk →
    vecGet sendTime u + NetworkGraph.walkWeight walk ≤ vecGet recvTime v ∧
    0 ≤ NetworkGraph.walkWeight walk ∧
    vecGet sendTime u ≤ vecGet recvTime v) ∧
  (∀ u walk, walk ≠ [] → ¬ NetworkGraph.IsValidWalk msgs u u walk)

/-- Synchronized two-list structural check `recvTime[i] ≤ sendTime[i]` in `O(n)` steps. -/
private def recvLeSendSteps : Nat → List Int → List Int → Bool
  | 0, [], [] => true
  | k + 1, r :: rs, s :: ss => decide (r ≤ s) && recvLeSendSteps k rs ss
  | _, _, _ => false

private theorem recvLeSendSteps_sound :
    ∀ (k : Nat) (recv send : List Int),
    recvLeSendSteps k recv send = true →
    ∀ i, i < k → vecGet recv i ≤ vecGet send i
  | 0, [], [], _, _, hi => by omega
  | k + 1, r :: rs, s :: ss, h, i, hi => by
    unfold recvLeSendSteps at h
    rw [Bool.and_eq_true] at h
    match i with
    | 0 =>
      simp only [vecGet, List.getD_cons_zero]
      exact of_decide_eq_true h.1
    | i' + 1 =>
      simp only [vecGet, List.getD_cons_succ]
      exact recvLeSendSteps_sound k rs ss h.2 i' (by omega)

/-- Executable `O(n + |msgs| · n)` checker for dual-clock causal propagation delay & acyclicity
    (with exact length locks on `sendTime`, `recvTime`, and `rank`; `O(n)` local clock scan via
    `recvLeSendSteps`, and `O(n)` per-edge `List` endpoint lookup in `msgs.all`). -/
def causalPropagationCheck (n : Nat) (sendTime recvTime : List Int)
    (rank : List Nat) (msgs : List NetworkGraph.WEdge) : Bool :=
  vecShapeCheck sendTime n &&
  vecShapeCheck recvTime n &&
  vecShapeCheck rank n &&
  recvLeSendSteps n recvTime sendTime &&
  msgs.all (fun (u, v, d) =>
    decide (u < n) && decide (v < n) && decide (0 ≤ d) &&
    decide (vecGet sendTime u + d ≤ vecGet recvTime v) &&
    decide (natGet rank u < natGet rank v))

private theorem causal_walk_delay_bound (n : Nat) (sendTime recvTime : List Int)
    (msgs : List NetworkGraph.WEdge)
    (hlocal : ∀ i, i < n → vecGet recvTime i ≤ vecGet sendTime i)
    (hedge : ∀ u v d, (u, v, d) ∈ msgs →
      u < n ∧ v < n ∧ 0 ≤ d ∧ vecGet sendTime u + d ≤ vecGet recvTime v) :
    ∀ u v walk, walk ≠ [] → NetworkGraph.IsValidWalk msgs u v walk →
      vecGet sendTime u + NetworkGraph.walkWeight walk ≤ vecGet recvTime v ∧
      0 ≤ NetworkGraph.walkWeight walk
  | _, _, [], hne, _ => False.elim (hne rfl)
  | s, t, [(u, v, d)], _, ⟨hmem, hsu, hvt⟩ => by
    subst hsu
    simp only [NetworkGraph.IsValidWalk] at hvt
    subst hvt
    rcases hedge s v d hmem with ⟨_, _, hd, hdel⟩
    simp only [NetworkGraph.walkWeight, Int.add_zero]
    exact ⟨hdel, hd⟩
  | s, t, (u, v, d) :: e2 :: rest, _, ⟨hmem, hsu, hrest⟩ => by
    subst hsu
    rcases hedge s v d hmem with ⟨_, hv, hd, hdel⟩
    have hih := causal_walk_delay_bound n sendTime recvTime msgs hlocal hedge v t (e2 :: rest)
      (by simp) hrest
    have hlocv := hlocal v hv
    have hww : NetworkGraph.walkWeight ((s, v, d) :: e2 :: rest) =
        d + NetworkGraph.walkWeight (e2 :: rest) := rfl
    rw [hww]
    exact ⟨by omega, by omega⟩

private theorem causal_walk_rank_lt (rank : List Nat) (msgs : List NetworkGraph.WEdge)
    (hrank : ∀ u v d, (u, v, d) ∈ msgs → natGet rank u < natGet rank v) :
    ∀ u v walk, walk ≠ [] → NetworkGraph.IsValidWalk msgs u v walk →
      natGet rank u < natGet rank v
  | _, _, [], hne, _ => False.elim (hne rfl)
  | s, t, [(u, v, d)], _, ⟨hmem, hsu, hvt⟩ => by
    subst hsu
    simp only [NetworkGraph.IsValidWalk] at hvt
    subst hvt
    exact hrank s v d hmem
  | s, t, (u, v, d) :: e2 :: rest, _, ⟨hmem, hsu, hrest⟩ => by
    subst hsu
    have h1 := hrank s v d hmem
    have h2 := causal_walk_rank_lt rank msgs hrank v t (e2 :: rest) (by simp) hrest
    exact Nat.lt_trans h1 h2

/-- Soundness Theorem:
    `causalPropagationCheck = true → CausalPropagationSpec n sendTime recvTime msgs`. -/
theorem causal_propagation_sound (n : Nat) (sendTime recvTime : List Int)
    (rank : List Nat) (msgs : List NetworkGraph.WEdge)
    (h : causalPropagationCheck n sendTime recvTime rank msgs = true) :
    CausalPropagationSpec n sendTime recvTime msgs := by
  unfold causalPropagationCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hsShape := vecShape_sound sendTime n h.1.1.1.1
  have hrShape := vecShape_sound recvTime n h.1.1.1.2
  have hlocal : ∀ i, i < n → vecGet recvTime i ≤ vecGet sendTime i :=
    recvLeSendSteps_sound n recvTime sendTime h.1.2
  have hedgeFull : ∀ u v d, (u, v, d) ∈ msgs →
      u < n ∧ v < n ∧ 0 ≤ d ∧ vecGet sendTime u + d ≤ vecGet recvTime v ∧
      natGet rank u < natGet rank v := by
    intro u v d hmem
    have ha := List.all_eq_true.mp h.2 (u, v, d) hmem
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ha
    exact ⟨of_decide_eq_true ha.1.1.1.1, of_decide_eq_true ha.1.1.1.2,
           of_decide_eq_true ha.1.1.2, of_decide_eq_true ha.1.2, of_decide_eq_true ha.2⟩
  have hedge : ∀ u v d, (u, v, d) ∈ msgs →
      u < n ∧ v < n ∧ 0 ≤ d ∧ vecGet sendTime u + d ≤ vecGet recvTime v := fun u v d hm =>
    let ⟨hu, hv, hd, hdel, _⟩ := hedgeFull u v d hm
    ⟨hu, hv, hd, hdel⟩
  have hrank : ∀ u v d, (u, v, d) ∈ msgs → natGet rank u < natGet rank v := fun u v d hm =>
    let ⟨_, _, _, _, hr⟩ := hedgeFull u v d hm
    hr
  refine ⟨hsShape, hrShape, hlocal, hedge, ?_, ?_⟩
  · intro u v walk hne hwalk
    rcases causal_walk_delay_bound n sendTime recvTime msgs hlocal hedge u v walk hne hwalk with ⟨hbd, hnn⟩
    exact ⟨hbd, hnn, by omega⟩
  · intro u walk hne hcyc
    have hlt := causal_walk_rank_lt rank msgs hrank u u walk hne hcyc
    exact Nat.lt_irrefl _ hlt

end WorldFold.CausalPit
