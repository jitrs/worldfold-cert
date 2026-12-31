import WorldFold.Basic

/-!
  `WorldFold.NetworkGraph` — Soundness theorems for graph potentials & flows:
  1. Shortest-path potential global optimality over all walks (`ShortestPathOptimal`),
  2. Negative-cycle witness refuting any shortest-path potential (`¬ ∃ pi, IsShortestPotential edges pi`),
  3. Longest-walk potential global optimality (`LongestPathOptimal`; does not require a DAG assumption
     and covers DAG Critical Path Method (CPM) as a special case),
  4. Max-Flow Min-Cut strong duality (`MaxFlowMinCutOptimal`, exporting `flowValue = cutCap` and `s, t < n, s ≠ t`),
  5. Min-Cost Flow potential global optimality over all feasible integer supply flows (`MinCostFlowOptimal`).
-/

namespace WorldFold.NetworkGraph

/-- Weighted directed edge `(u, v, w)`. -/
abbrev WEdge := Nat × Nat × Int

/-- Total weight of a directed walk. -/
def walkWeight : List WEdge → Int
  | [] => 0
  | (_, _, w) :: rest => w + walkWeight rest

/-- Predicate that `walk` is a valid directed walk from `s` to `t` using edges in `edges`. -/
def IsValidWalk (edges : List WEdge) : Nat → Nat → List WEdge → Prop
  | s, t, [] => s = t
  | s, t, (u, v, w) :: rest =>
      (u, v, w) ∈ edges ∧ s = u ∧ IsValidWalk edges v t rest

/-- Valid shortest-path node potential: `pi[u] + w ≥ pi[v]` for all edges `(u, v, w)`. -/
def IsShortestPotential (edges : List WEdge) (pi : Nat → Int) : Prop :=
  ∀ u v w, (u, v, w) ∈ edges → pi v ≤ pi u + w

/-- Shortest-path global optimality over ALL valid walks from `s` to `t`. -/
def ShortestPathOptimal (edges : List WEdge) (s t : Nat) (wStar : List WEdge) : Prop :=
  IsValidWalk edges s t wStar ∧
  ∀ walk, IsValidWalk edges s t walk → walkWeight wStar ≤ walkWeight walk

/-- Longest-path / CPM global optimality over ALL valid walks from `s` to `t`. -/
def LongestPathOptimal (edges : List WEdge) (s t : Nat) (wStar : List WEdge) : Prop :=
  IsValidWalk edges s t wStar ∧
  ∀ walk, IsValidWalk edges s t walk → walkWeight walk ≤ walkWeight wStar

/-- Executable membership check for a weighted edge. -/
private def edgeMemCheck (e : WEdge) (edges : List WEdge) : Bool :=
  edges.any (fun e' => decide (e = e'))

private theorem edgeMemCheck_sound {e : WEdge} {edges : List WEdge}
    (h : edgeMemCheck e edges = true) : e ∈ edges := by
  unfold edgeMemCheck at h
  rw [List.any_eq_true] at h
  rcases h with ⟨e', hmem, heq⟩
  rw [of_decide_eq_true heq]
  exact hmem

/-- Executable checker for a valid walk from `s` to `t`. -/
def validWalkCheck (edges : List WEdge) : Nat → Nat → List WEdge → Bool
  | s, t, [] => decide (s = t)
  | s, t, (u, v, w) :: rest =>
      edgeMemCheck (u, v, w) edges && decide (s = u) && validWalkCheck edges v t rest

theorem validWalkCheck_sound (edges : List WEdge) :
    ∀ (s t : Nat) (walk : List WEdge),
    validWalkCheck edges s t walk = true → IsValidWalk edges s t walk
  | s, t, [], h => by
      simp only [IsValidWalk]
      exact of_decide_eq_true h
  | s, t, (u, v, w) :: rest, h => by
      unfold validWalkCheck at h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact ⟨edgeMemCheck_sound h.1.1, of_decide_eq_true h.1.2,
             validWalkCheck_sound edges v t rest h.2⟩

private theorem shortest_potential_walk_bound (edges : List WEdge) (pi : Nat → Int)
    (hpi : IsShortestPotential edges pi) :
    ∀ (s t : Nat) (walk : List WEdge),
    IsValidWalk edges s t walk → pi t - pi s ≤ walkWeight walk
  | s, t, [], h => by
      simp only [IsValidWalk] at h
      subst h
      simp [walkWeight]
  | s, t, (u, v, w) :: rest, ⟨hmem, hsu, hrest⟩ => by
      subst hsu
      have hedge := hpi s v w hmem
      have hih := shortest_potential_walk_bound edges pi hpi v t rest hrest
      simp only [walkWeight]
      omega

private theorem longest_potential_walk_bound (edges : List WEdge) (pi : Nat → Int)
    (hpi : ∀ u v w, (u, v, w) ∈ edges → pi u + w ≤ pi v) :
    ∀ (s t : Nat) (walk : List WEdge),
    IsValidWalk edges s t walk → walkWeight walk ≤ pi t - pi s
  | s, t, [], h => by
      simp only [IsValidWalk] at h
      subst h
      simp [walkWeight]
  | s, t, (u, v, w) :: rest, ⟨hmem, hsu, hrest⟩ => by
      subst hsu
      have hedge := hpi s v w hmem
      have hih := longest_potential_walk_bound edges pi hpi v t rest hrest
      simp only [walkWeight]
      omega

/-- Executable checker for shortest-path global optimality via node potential `dist`
    (checks that `s`, `t`, and all edge endpoints are in bounds of `dist` to prevent silent zero-padding). -/
def shortestPathCheck (edges : List WEdge) (s t : Nat)
    (wStar : List WEdge) (dist : List Int) : Bool :=
  decide (s < dist.length) && decide (t < dist.length) &&
  edges.all (fun (u, v, _) => decide (u < dist.length) && decide (v < dist.length)) &&
  validWalkCheck edges s t wStar &&
  edges.all (fun (u, v, w) => decide (vecGet dist v ≤ vecGet dist u + w)) &&
  decide (walkWeight wStar = vecGet dist t - vecGet dist s)

theorem shortestPath_sound (edges : List WEdge) (s t : Nat)
    (wStar : List WEdge) (dist : List Int)
    (h : shortestPathCheck edges s t wStar dist = true) :
    ShortestPathOptimal edges s t wStar := by
  unfold shortestPathCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at h
  have hw := validWalkCheck_sound edges s t wStar h.1.1.2
  have hpi : IsShortestPotential edges (vecGet dist) := by
    intro u v w hmem
    have hall := List.all_eq_true.mp h.1.2 (u, v, w) hmem
    exact of_decide_eq_true hall
  have htight : walkWeight wStar = vecGet dist t - vecGet dist s := of_decide_eq_true h.2
  refine ⟨hw, fun walk hwalk => ?_⟩
  rw [htight]
  exact shortest_potential_walk_bound edges (vecGet dist) hpi s t walk hwalk

/-- Executable checker for a negative-weight cycle starting and ending at `v0`. -/
def negCycleCheck (edges : List WEdge) (v0 : Nat) (cyc : List WEdge) : Bool :=
  validWalkCheck edges v0 v0 cyc && decide (walkWeight cyc < 0)

/-- A valid negative cycle refutes the existence of ANY shortest-path potential. -/
theorem negCycle_refutes_potential (edges : List WEdge) (v0 : Nat) (cyc : List WEdge)
    (h : negCycleCheck edges v0 cyc = true) :
    ¬ ∃ pi : Nat → Int, IsShortestPotential edges pi := by
  unfold negCycleCheck at h
  rw [Bool.and_eq_true] at h
  have hwalk := validWalkCheck_sound edges v0 v0 cyc h.1
  have hneg : walkWeight cyc < 0 := of_decide_eq_true h.2
  intro ⟨pi, hpi⟩
  have hbd := shortest_potential_walk_bound edges pi hpi v0 v0 cyc hwalk
  omega

/-- Executable checker for longest-walk global optimality via node potential `earliest`
    (checks that `s`, `t`, and all edge endpoints are in bounds of `earliest`; covers DAG CPM
    without requiring a separate DAG certificate). -/
def longestPathCheck (edges : List WEdge) (s t : Nat)
    (wStar : List WEdge) (earliest : List Int) : Bool :=
  decide (s < earliest.length) && decide (t < earliest.length) &&
  edges.all (fun (u, v, _) => decide (u < earliest.length) && decide (v < earliest.length)) &&
  validWalkCheck edges s t wStar &&
  edges.all (fun (u, v, w) => decide (vecGet earliest u + w ≤ vecGet earliest v)) &&
  decide (walkWeight wStar = vecGet earliest t - vecGet earliest s)

theorem longestPath_sound (edges : List WEdge) (s t : Nat)
    (wStar : List WEdge) (earliest : List Int)
    (h : longestPathCheck edges s t wStar earliest = true) :
    LongestPathOptimal edges s t wStar := by
  unfold longestPathCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at h
  have hw := validWalkCheck_sound edges s t wStar h.1.1.2
  have hpi : ∀ u v w, (u, v, w) ∈ edges →
      vecGet earliest u + w ≤ vecGet earliest v := by
    intro u v w hmem
    have hall := List.all_eq_true.mp h.1.2 (u, v, w) hmem
    exact of_decide_eq_true hall
  have htight : walkWeight wStar = vecGet earliest t - vecGet earliest s := of_decide_eq_true h.2
  refine ⟨hw, fun walk hwalk => ?_⟩
  rw [htight]
  exact longest_potential_walk_bound edges (vecGet earliest) hpi s t walk hwalk

/-! ### Part 2: Max-Flow Min-Cut Strong Duality -/

/-- Valid `s`-`t` flow on `n` vertices with capacity matrix `cap`. -/
def ValidFlow (n : Nat) (cap : List (List Int)) (s t : Nat) (f : Nat → Nat → Int) : Prop :=
  (∀ u v, u < n → v < n → 0 ≤ f u v ∧ f u v ≤ matGet cap u v) ∧
  (∀ v, v < n → v ≠ s → v ≠ t →
    rangeSum n (fun u => f v u) - rangeSum n (fun u => f u v) = 0)

/-- Net flow leaving source `s`. -/
def flowValue (n s : Nat) (f : Nat → Nat → Int) : Int :=
  rangeSum n (fun v => f s v) - rangeSum n (fun v => f v s)

/-- Valid `s`-`t` cut indicator `inS` (`inS s = true`, `inS t = false`). -/
def ValidCut (s t : Nat) (inS : Nat → Bool) : Prop :=
  inS s = true ∧ inS t = false

/-- Capacity of cut `inS`: sum of `cap[u,v]` over `u ∈ S, v ∉ S`. -/
def cutCap (n : Nat) (cap : List (List Int)) (inS : Nat → Bool) : Int :=
  rangeSum n (fun u =>
    if inS u then rangeSum n (fun v => if inS v then 0 else matGet cap u v) else 0)

/-- Max-Flow Min-Cut strong optimality: `s, t < n` with `s ≠ t`, `flowValue = cutCap`,
    `fStar` maximizes flow over ALL valid flows, AND `inSStar` minimizes cut capacity over ALL valid `s`-`t` cuts. -/
def MaxFlowMinCutOptimal (n : Nat) (cap : List (List Int)) (s t : Nat)
    (fStar : List (List Int)) (inSStar : List Bool) : Prop :=
  s < n ∧ t < n ∧ s ≠ t ∧
  flowValue n s (matGet fStar) = cutCap n cap (boolGet inSStar) ∧
  ValidFlow n cap s t (matGet fStar) ∧
  ValidCut s t (boolGet inSStar) ∧
  (∀ f, ValidFlow n cap s t f → flowValue n s f ≤ flowValue n s (matGet fStar)) ∧
  (∀ inS, ValidCut s t inS → cutCap n cap (boolGet inSStar) ≤ cutCap n cap inS)

/-- Weak duality lemma: for ANY valid flow `f` and ANY valid `s`-`t` cut `inS`,
    `flowValue n s f ≤ cutCap n cap inS`. -/
theorem maxFlow_le_minCut (n : Nat) (cap : List (List Int)) (s t : Nat)
    (hs : s < n)
    (f : Nat → Nat → Int) (hf : ValidFlow n cap s t f)
    (inS : Nat → Bool) (hcut : ValidCut s t inS) :
    flowValue n s f ≤ cutCap n cap inS := by
  -- Sum net outflow over all u ∈ S equals flowValue n s f
  have hsumS :
      rangeSum n (fun u => if inS u then rangeSum n (fun v => f u v) - rangeSum n (fun v => f v u) else 0) =
      flowValue n s f := by
    rw [rangeSum_single n s _ hs]
    · simp [hcut.1, flowValue]
    · intro u hu hne
      by_cases hsu : inS u = true
      · have hut : u ≠ t := by
          intro heq; rw [heq] at hsu; rw [hcut.2] at hsu; exact Bool.noConfusion hsu
        simp [hsu, hf.2 u hu hne hut]
      · simp [hsu]
  -- Rewrite net outflow over S as (S → ¬S) - (¬S → S)
  have hsplit :
      rangeSum n (fun u => if inS u then rangeSum n (fun v => f u v) - rangeSum n (fun v => f v u) else 0) =
      rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then 0 else f u v) else 0) -
      rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then 0 else f v u) else 0) := by
    have hS_cancel :
        rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then f u v else 0) else 0) =
        rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then f v u else 0) else 0) := by
      have h1 :
          rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then f u v else 0) else 0) =
          rangeSum n (fun u => rangeSum n (fun v => if inS u && inS v then f u v else 0)) := by
        apply rangeSum_congr; intro u _
        by_cases hu : inS u = true
        · simp [hu]
        · simp [hu, rangeSum_zero]
      have h2 :
          rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then f v u else 0) else 0) =
          rangeSum n (fun u => rangeSum n (fun v => if inS u && inS v then f v u else 0)) := by
        apply rangeSum_congr; intro u _
        by_cases hu : inS u = true
        · simp [hu]
        · simp [hu, rangeSum_zero]
      rw [h1, h2, rangeSum_swap]
      apply rangeSum_congr; intro v _
      apply rangeSum_congr; intro u _
      rw [Bool.and_comm]
    have hrow : ∀ u, u < n →
        (if inS u then rangeSum n (fun v => f u v) - rangeSum n (fun v => f v u) else 0) =
        ((if inS u then rangeSum n (fun v => if inS v then f u v else 0) else 0) +
         (if inS u then rangeSum n (fun v => if inS v then 0 else f u v) else 0)) -
        ((if inS u then rangeSum n (fun v => if inS v then f v u else 0) else 0) +
         (if inS u then rangeSum n (fun v => if inS v then 0 else f v u) else 0)) := by
      intro u _
      by_cases hu : inS u = true
      · simp only [hu, ↓reduceIte]
        have ha : rangeSum n (fun v => f u v) =
            rangeSum n (fun v => if inS v then f u v else 0) +
            rangeSum n (fun v => if inS v then 0 else f u v) := by
          rw [← rangeSum_add]
          apply rangeSum_congr; intro v _
          by_cases hv : inS v = true <;> simp [hv]
        have hb : rangeSum n (fun v => f v u) =
            rangeSum n (fun v => if inS v then f v u else 0) +
            rangeSum n (fun v => if inS v then 0 else f v u) := by
          rw [← rangeSum_add]
          apply rangeSum_congr; intro v _
          by_cases hv : inS v = true <;> simp [hv]
        rw [ha, hb]
      · simp [hu]
    rw [rangeSum_congr n _ _ hrow, rangeSum_sub, rangeSum_add, rangeSum_add, hS_cancel]
    omega
  have hback_nn :
      0 ≤ rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then 0 else f v u) else 0) := by
    apply rangeSum_nonneg; intro u hu
    by_cases hsu : inS u = true
    · simp only [hsu, ↓reduceIte]
      apply rangeSum_nonneg; intro v hv
      by_cases hsv : inS v = true
      · simp [hsv]
      · simp only [hsv, Bool.false_eq_true, ↓reduceIte]; exact (hf.1 v u hv hu).1
    · simp [hsu]
  have hfwd_le :
      rangeSum n (fun u => if inS u then rangeSum n (fun v => if inS v then 0 else f u v) else 0) ≤
      cutCap n cap inS := by
    unfold cutCap
    apply rangeSum_le_rangeSum; intro u hu
    by_cases hsu : inS u = true
    · simp only [hsu, ↓reduceIte]
      apply rangeSum_le_rangeSum; intro v hv
      by_cases hsv : inS v = true
      · simp [hsv]
      · simp only [hsv, Bool.false_eq_true, ↓reduceIte]; exact (hf.1 u v hu hv).2
    · simp [hsu]
  rw [← hsumS, hsplit]
  omega

/-- Executable checker for Max-Flow Min-Cut strong duality certificate with exact input shape checks. -/
def maxFlowMinCutCheck (n : Nat) (cap : List (List Int)) (s t : Nat)
    (fStar : List (List Int)) (inSStar : List Bool) : Bool :=
  matShapeCheck cap n n &&
  matShapeCheck fStar n n &&
  vecShapeCheck inSStar n &&
  decide (s < n) && decide (t < n) && decide (s ≠ t) &&
  decide (boolGet inSStar s = true) && decide (boolGet inSStar t = false) &&
  rangeAll n (fun u =>
    rangeAll n (fun v =>
      decide (0 ≤ matGet fStar u v) && decide (matGet fStar u v ≤ matGet cap u v))) &&
  rangeAll n (fun v =>
    decide (v = s) || decide (v = t) ||
    decide (rangeSum n (fun u => matGet fStar v u) - rangeSum n (fun u => matGet fStar u v) = 0)) &&
  decide (flowValue n s (matGet fStar) = cutCap n cap (boolGet inSStar))

theorem maxFlowMinCut_sound (n : Nat) (cap : List (List Int)) (s t : Nat)
    (fStar : List (List Int)) (inSStar : List Bool)
    (h : maxFlowMinCutCheck n cap s t fStar inSStar = true) :
    MaxFlowMinCutOptimal n cap s t fStar inSStar := by
  unfold maxFlowMinCutCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, _, _, hs0, ht0, hst0, hcutS, hcutT, hcapAll, hbalAll, heq0⟩
  have hs : s < n := of_decide_eq_true hs0
  have ht : t < n := of_decide_eq_true ht0
  have hst : s ≠ t := of_decide_eq_true hst0
  have hcut : ValidCut s t (boolGet inSStar) :=
    ⟨of_decide_eq_true hcutS, of_decide_eq_true hcutT⟩
  have hflow : ValidFlow n cap s t (matGet fStar) := by
    refine ⟨?_, ?_⟩
    · intro u v hu hv
      have h1 := rangeAll_sound n _ (rangeAll_sound n _ hcapAll u hu) v hv
      rw [Bool.and_eq_true] at h1
      exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩
    · intro v hv hvs hvt
      have h1 := rangeAll_sound n _ hbalAll v hv
      rw [Bool.or_eq_true, Bool.or_eq_true] at h1
      rcases h1 with (heqs | heqt) | hbal
      · exact False.elim (hvs (of_decide_eq_true heqs))
      · exact False.elim (hvt (of_decide_eq_true heqt))
      · exact of_decide_eq_true hbal
  have heq : flowValue n s (matGet fStar) = cutCap n cap (boolGet inSStar) :=
    of_decide_eq_true heq0
  refine ⟨hs, ht, hst, heq, hflow, hcut, ?_, ?_⟩
  · intro f hf
    rw [heq]
    exact maxFlow_le_minCut n cap s t hs f hf (boolGet inSStar) hcut
  · intro inS hinS
    rw [← heq]
    exact maxFlow_le_minCut n cap s t hs (matGet fStar) hflow inS hinS

/-! ### Part 3: Min-Cost Flow Potential Global Optimality -/

/-- Feasible flow for node supply/demand vector `supply` and capacity matrix `cap`. -/
def FeasibleSupplyFlow (n : Nat) (cap : List (List Int)) (supply : List Int)
    (f : Nat → Nat → Int) : Prop :=
  (∀ u v, u < n → v < n → 0 ≤ f u v ∧ f u v ≤ matGet cap u v) ∧
  (∀ v, v < n →
    rangeSum n (fun u => f v u) - rangeSum n (fun u => f u v) = vecGet supply v)

/-- Total cost of flow `f` under edge cost matrix `cost`. -/
def flowCost (n : Nat) (cost : List (List Int)) (f : Nat → Nat → Int) : Int :=
  rangeSum n (fun u => rangeSum n (fun v => matGet cost u v * f u v))

/-- Global minimum-cost optimality over ALL feasible integer supply/demand flows. -/
def MinCostFlowOptimal (n : Nat) (cap cost : List (List Int)) (supply : List Int)
    (fStar : List (List Int)) : Prop :=
  FeasibleSupplyFlow n cap supply (matGet fStar) ∧
  ∀ f, FeasibleSupplyFlow n cap supply f →
    flowCost n cost (matGet fStar) ≤ flowCost n cost f

/-- Dual lower bound value for node potentials `pi` and edge capacity duals `z ≥ 0`. -/
def minCostDualObj (n : Nat) (cap : List (List Int)) (supply pi : List Int)
    (z : List (List Int)) : Int :=
  rangeSum n (fun v => vecGet pi v * vecGet supply v) -
  rangeSum n (fun u => rangeSum n (fun v => matGet z u v * matGet cap u v))

/-- Executable checker for Min-Cost Flow global optimality via `(pi, z)` with exact input shape checks. -/
def minCostFlowCheck (n : Nat) (cap cost : List (List Int)) (supply : List Int)
    (fStar : List (List Int)) (pi : List Int) (z : List (List Int)) : Bool :=
  matShapeCheck cap n n &&
  matShapeCheck cost n n &&
  vecShapeCheck supply n &&
  matShapeCheck fStar n n &&
  vecShapeCheck pi n &&
  matShapeCheck z n n &&
  rangeAll n (fun u =>
    rangeAll n (fun v =>
      decide (0 ≤ matGet fStar u v) && decide (matGet fStar u v ≤ matGet cap u v))) &&
  rangeAll n (fun v =>
    decide (rangeSum n (fun u => matGet fStar v u) - rangeSum n (fun u => matGet fStar u v) = vecGet supply v)) &&
  rangeAll n (fun u =>
    rangeAll n (fun v =>
      decide (0 ≤ matGet z u v) &&
      decide (0 ≤ matGet cost u v - vecGet pi u + vecGet pi v + matGet z u v))) &&
  decide (flowCost n cost (matGet fStar) = minCostDualObj n cap supply pi z)

theorem minCostFlow_sound (n : Nat) (cap cost : List (List Int)) (supply : List Int)
    (fStar : List (List Int)) (pi : List Int) (z : List (List Int))
    (h : minCostFlowCheck n cap cost supply fStar pi z = true) :
    MinCostFlowOptimal n cap cost supply fStar := by
  unfold minCostFlowCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hprim : FeasibleSupplyFlow n cap supply (matGet fStar) := by
    refine ⟨?_, ?_⟩
    · intro u v hu hv
      have h1 := rangeAll_sound n _ (rangeAll_sound n _ h.1.1.1.2 u hu) v hv
      rw [Bool.and_eq_true] at h1
      exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩
    · intro v hv
      exact of_decide_eq_true (rangeAll_sound n _ h.1.1.2 v hv)
  have hz_nn : ∀ u v, u < n → v < n → 0 ≤ matGet z u v := fun u v hu hv => by
    have h1 := rangeAll_sound n _ (rangeAll_sound n _ h.1.2 u hu) v hv
    rw [Bool.and_eq_true] at h1
    exact of_decide_eq_true h1.1
  have hred_nn : ∀ u v, u < n → v < n →
      0 ≤ matGet cost u v - vecGet pi u + vecGet pi v + matGet z u v := fun u v hu hv => by
    have h1 := rangeAll_sound n _ (rangeAll_sound n _ h.1.2 u hu) v hv
    rw [Bool.and_eq_true] at h1
    exact of_decide_eq_true h1.2
  have hgap : flowCost n cost (matGet fStar) = minCostDualObj n cap supply pi z :=
    of_decide_eq_true h.2
  refine ⟨hprim, fun f hf => ?_⟩
  rw [hgap]
  -- Reduced cost identity:
  -- ∑_{u,v} (c[u,v] - pi[u] + pi[v] + z[u,v]) f[u,v] ≥ 0
  have hrc_nn : 0 ≤ rangeSum n (fun u => rangeSum n (fun v =>
      (matGet cost u v - vecGet pi u + vecGet pi v + matGet z u v) * f u v)) := by
    apply rangeSum_nonneg; intro u hu
    apply rangeSum_nonneg; intro v hv
    exact Int.mul_nonneg (hred_nn u v hu hv) (hf.1 u v hu hv).1
  have hpi_sum :
      rangeSum n (fun u => rangeSum n (fun v => vecGet pi u * f u v)) -
      rangeSum n (fun u => rangeSum n (fun v => vecGet pi v * f u v)) =
      rangeSum n (fun v => vecGet pi v * vecGet supply v) := by
    rw [rangeSum_swap n n (fun u v => vecGet pi v * f u v)]
    rw [← rangeSum_sub]
    apply rangeSum_congr; intro v hv
    rw [rangeSum_mul_left, rangeSum_mul_left, ← Int.mul_sub, hf.2 v hv]
  have hz_le :
      rangeSum n (fun u => rangeSum n (fun v => matGet z u v * f u v)) ≤
      rangeSum n (fun u => rangeSum n (fun v => matGet z u v * matGet cap u v)) := by
    apply rangeSum_le_rangeSum; intro u hu
    apply rangeSum_le_rangeSum; intro v hv
    exact Int.mul_le_mul_of_nonneg_left (hf.1 u v hu hv).2 (hz_nn u v hu hv)
  have hexpand :
      rangeSum n (fun u => rangeSum n (fun v =>
        (matGet cost u v - vecGet pi u + vecGet pi v + matGet z u v) * f u v)) =
      flowCost n cost f
      - rangeSum n (fun u => rangeSum n (fun v => vecGet pi u * f u v))
      + rangeSum n (fun u => rangeSum n (fun v => vecGet pi v * f u v))
      + rangeSum n (fun u => rangeSum n (fun v => matGet z u v * f u v)) := by
    unfold flowCost
    have hpt : ∀ u, u < n →
        rangeSum n (fun v => (matGet cost u v - vecGet pi u + vecGet pi v + matGet z u v) * f u v) =
        rangeSum n (fun v => matGet cost u v * f u v)
        - rangeSum n (fun v => vecGet pi u * f u v)
        + rangeSum n (fun v => vecGet pi v * f u v)
        + rangeSum n (fun v => matGet z u v * f u v) := by
      intro u _
      have hinner : ∀ v, v < n →
          (matGet cost u v - vecGet pi u + vecGet pi v + matGet z u v) * f u v =
          matGet cost u v * f u v - vecGet pi u * f u v + vecGet pi v * f u v + matGet z u v * f u v := by
        intro v _
        simp only [Int.add_mul, Int.sub_mul]
      rw [rangeSum_congr n _ _ hinner, rangeSum_add, rangeSum_add, rangeSum_sub]
    rw [rangeSum_congr n _ _ hpt, rangeSum_add, rangeSum_add, rangeSum_sub]
  unfold minCostDualObj
  omega

end WorldFold.NetworkGraph
