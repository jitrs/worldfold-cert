import WorldFold.Basic

/-!
  `WorldFold.GraphCausal` — Soundness theorems for:
  1. `dag_acyclic`: topological bijection & strict rank implies NO directed cycle of any length `k ≥ 1`.
  2. `d_separated`: Bayes-Ball closed reachable tables imply NO Pearl active trail (active walk) of any length.
  3. `backdoor` & `minimal_backdoor`: Pearl's Backdoor Criterion and inclusion-minimal adjustment sets.
  4. `sid_zero` & `sid_zero_subgraph`: exact `SID(G, H) = 0` plus formal equivalence
     `SidZero ↔ IsDag G ∧ IsDag H ∧ IsDirectedSubgraph G H` (cf. Peters & Bühlmann 2015, arXiv Prop. 7).
-/

namespace WorldFold.GraphCausal

/-! ### 1. Directed Paths & DAG Acyclicity -/

/-- A directed path of length `k` from `u` to `v` in graph `(n, adj)`. -/
def IsDirPathLen (n : Nat) (adj : List (List Bool)) (k : Nat) (path : Nat → Nat) : Prop :=
  (∀ i, i ≤ k → path i < n) ∧
  (∀ i, i < k → matBGet adj (path i) (path (i + 1)) = true)

/-- `v` is reachable from `u` via a directed path of length `k ≥ 0`. -/
def IsDirPath (n : Nat) (adj : List (List Bool)) (u v : Nat) : Prop :=
  ∃ k path, IsDirPathLen n adj k path ∧ path 0 = u ∧ path k = v

/-- Genuine mathematical DAG property: NO directed cycle of any length `k ≥ 1`. -/
def IsDag (n : Nat) (adj : List (List Bool)) : Prop :=
  ∀ k path, 0 < k → IsDirPathLen n adj k path → path 0 ≠ path k

/-- Executable checker for topological bijection `topo` / `rank` and strict edge rank
    with exact input shape checks (`topo` bijection is checked as an auxiliary witness). -/
def dagAcyclicCheck (n : Nat) (adj : List (List Bool)) (topo rank : List Nat) : Bool :=
  matShapeCheck adj n n &&
  vecShapeCheck topo n &&
  vecShapeCheck rank n &&
  rangeAll n (fun pos =>
    let node := natGet topo pos
    decide (node < n) && decide (natGet rank node = pos)) &&
  rangeAll n (fun u =>
    rangeAll n (fun v =>
      !(matBGet adj u v) || decide (natGet rank u < natGet rank v)))

private theorem edge_rank_lt (n : Nat) (adj : List (List Bool)) (topo rank : List Nat)
    (h : dagAcyclicCheck n adj topo rank = true) :
    ∀ u v, u < n → v < n → matBGet adj u v = true → natGet rank u < natGet rank v := by
  unfold dagAcyclicCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  intro u v hu hv hedge
  have h1 := rangeAll_sound n _ h.2 u hu
  have h2 := rangeAll_sound n _ h1 v hv
  rw [Bool.or_eq_true, hedge] at h2
  rcases h2 with hfalse | hlt
  · exact Bool.noConfusion hfalse
  · exact of_decide_eq_true hlt

private theorem path_rank_strictly_increases (n : Nat) (adj : List (List Bool)) (rank : List Nat)
    (hedge : ∀ u v, u < n → v < n → matBGet adj u v = true → natGet rank u < natGet rank v) :
    ∀ k path, 0 < k → IsDirPathLen n adj k path → natGet rank (path 0) < natGet rank (path k)
  | 0, _, hk, _ => False.elim (Nat.lt_irrefl 0 hk)
  | 1, path, _, ⟨hbound, hsteps⟩ =>
    hedge (path 0) (path 1) (hbound 0 (by omega)) (hbound 1 (by omega)) (hsteps 0 (by omega))
  | k + 2, path, _, ⟨hbound, hsteps⟩ => by
    have hprev := path_rank_strictly_increases n adj rank hedge (k + 1) path (by omega)
      ⟨fun i hi => hbound i (by omega), fun i hi => hsteps i (by omega)⟩
    have hlast := hedge (path (k + 1)) (path (k + 2))
      (hbound (k + 1) (by omega)) (hbound (k + 2) (by omega)) (hsteps (k + 1) (by omega))
    exact Nat.lt_trans hprev hlast

/-- Soundness Theorem: `dagAcyclicCheck = true → IsDag n adj`. -/
theorem dag_acyclic_sound (n : Nat) (adj : List (List Bool)) (topo rank : List Nat)
    (h : dagAcyclicCheck n adj topo rank = true) :
    IsDag n adj := by
  intro k path hk hpath heq
  have hlt := path_rank_strictly_increases n adj rank (edge_rank_lt n adj topo rank h) k path hk hpath
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-! ### 2. Directed Reachability Closure (Forward Descendants & Backward Ancestors) -/

/-- Forward reachability closure checker with exact input shape checks. -/
def forwardClosedCheck (n : Nat) (adj : List (List Bool)) (seed closed : List Bool) : Bool :=
  matShapeCheck adj n n &&
  vecShapeCheck seed n &&
  vecShapeCheck closed n &&
  rangeAll n (fun u => !(boolGet seed u) || boolGet closed u) &&
  rangeAll n (fun u =>
    rangeAll n (fun v => !(boolGet closed u && matBGet adj u v) || boolGet closed v))

/-- Backward reachability closure checker with exact input shape checks. -/
def backwardClosedCheck (n : Nat) (adj : List (List Bool)) (seed closed : List Bool) : Bool :=
  matShapeCheck adj n n &&
  vecShapeCheck seed n &&
  vecShapeCheck closed n &&
  rangeAll n (fun u => !(boolGet seed u) || boolGet closed u) &&
  rangeAll n (fun u =>
    rangeAll n (fun v => !(boolGet closed v && matBGet adj u v) || boolGet closed u))

theorem forwardClosed_sound (n : Nat) (adj : List (List Bool)) (seed closed : List Bool)
    (h : forwardClosedCheck n adj seed closed = true) :
    ∀ u v, u < n → v < n → boolGet seed u = true → IsDirPath n adj u v → boolGet closed v = true := by
  unfold forwardClosedCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hseed : ∀ u, u < n → boolGet seed u = true → boolGet closed u = true := by
    intro u hu hsu
    have h1 := rangeAll_sound n _ h.1.2 u hu
    rw [Bool.or_eq_true, hsu] at h1
    rcases h1 with hf | hc
    · exact Bool.noConfusion hf
    · exact hc
  have hstep : ∀ u v, u < n → v < n → boolGet closed u = true → matBGet adj u v = true → boolGet closed v = true := by
    intro u v hu hv hcu huv
    have h1 := rangeAll_sound n _ h.2 u hu
    have h2 := rangeAll_sound n _ h1 v hv
    rw [Bool.or_eq_true, hcu, huv] at h2
    rcases h2 with hf | hc
    · exact Bool.noConfusion hf
    · exact hc
  intro u v hu _ hsu ⟨k, path, ⟨hbound, hsteps⟩, hp0, hpk⟩
  rw [← hpk]
  have hstart : boolGet closed (path 0) = true := by rw [hp0]; exact hseed u hu hsu
  suffices ∀ m, m ≤ k → boolGet closed (path m) = true from this k (Nat.le_refl k)
  intro m hm
  induction m with
  | zero => exact hstart
  | succ j ih =>
    exact hstep (path j) (path (j + 1)) (hbound j (by omega)) (hbound (j + 1) (by omega))
      (ih (by omega)) (hsteps j (by omega))

theorem backwardClosed_sound (n : Nat) (adj : List (List Bool)) (seed closed : List Bool)
    (h : backwardClosedCheck n adj seed closed = true) :
    ∀ u v, u < n → v < n → boolGet seed v = true → IsDirPath n adj u v → boolGet closed u = true := by
  unfold backwardClosedCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hseed : ∀ v, v < n → boolGet seed v = true → boolGet closed v = true := by
    intro v hv hsv
    have h1 := rangeAll_sound n _ h.1.2 v hv
    rw [Bool.or_eq_true, hsv] at h1
    rcases h1 with hf | hc
    · exact Bool.noConfusion hf
    · exact hc
  have hstep : ∀ u v, u < n → v < n → boolGet closed v = true → matBGet adj u v = true → boolGet closed u = true := by
    intro u v hu hv hcv huv
    have h1 := rangeAll_sound n _ h.2 u hu
    have h2 := rangeAll_sound n _ h1 v hv
    rw [Bool.or_eq_true, hcv, huv] at h2
    rcases h2 with hf | hc
    · exact Bool.noConfusion hf
    · exact hc
  intro u v _ hv hsv ⟨k, path, ⟨hbound, hsteps⟩, hp0, hpk⟩
  rw [← hp0]
  have hend : boolGet closed (path k) = true := by rw [hpk]; exact hseed v hv hsv
  suffices ∀ d, d ≤ k → boolGet closed (path (k - d)) = true by
    have h0 := this k (Nat.le_refl k)
    rw [Nat.sub_self] at h0
    exact h0
  intro d hd
  induction d with
  | zero => rw [Nat.sub_zero]; exact hend
  | succ j ih =>
    have hidx : k - (j + 1) + 1 = k - j := by omega
    have hprev := ih (by omega)
    rw [← hidx] at hprev
    exact hstep (path (k - (j + 1))) (path (k - (j + 1) + 1))
      (hbound (k - (j + 1)) (by omega)) (hbound (k - (j + 1) + 1) (by omega))
      hprev (hsteps (k - (j + 1)) (by omega))

/-! ### 3. Pearl Active Trails & Bayes-Ball d-Separation -/

/-- A Pearl active trail of length `k ≥ 1` in `(n, adj)` given conditioning set `cond`.
    `dir i = true` means arriving at `trail i` from a child (traveling upward `v ← child`);
    `dir i = false` means arriving at `trail i` from a parent (traveling downward `parent → v`). -/
def IsActiveTrail (n : Nat) (adj : List (List Bool)) (cond : List Bool)
    (k : Nat) (trail : Nat → Nat) (dir : Nat → Bool) : Prop :=
  0 < k ∧
  (∀ i, i ≤ k → trail i < n) ∧
  (∀ i, i < k →
    (dir (i + 1) = true → matBGet adj (trail (i + 1)) (trail i) = true) ∧
    (dir (i + 1) = false → matBGet adj (trail i) (trail (i + 1)) = true)) ∧
  (∀ i, 0 < i → i < k →
    (dir i = true → boolGet cond (trail i) = false) ∧
    (dir i = false → dir (i + 1) = false → boolGet cond (trail i) = false) ∧
    (dir i = false → dir (i + 1) = true →
      ∃ c, c < n ∧ boolGet cond c = true ∧ IsDirPath n adj (trail i) c))

/-- Genuine mathematical d-separation (`Prop`):
    `x ≠ y` and there exists NO Pearl active trail of any length `k ≥ 1` from `x` to `y` given `cond`. -/
def DSeparated (n : Nat) (adj : List (List Bool)) (x y : Nat) (cond : List Bool) : Prop :=
  x ≠ y ∧
  ∀ k trail dir, IsActiveTrail n adj cond k trail dir → trail 0 = x → trail k = y → False

/-- Fast hoisted Bayes-Ball closure checker for source `x` independent of target `y`
    with exact input shape checks: verifies the closed reachable table `(hasCondDesc, visUp, visDown)`
    ONCE per `(x, cond)` (note: `hasCondDesc` is a superset of ancestors of `cond`). -/
private def bayesBallTableCheck (n : Nat) (adj : List (List Bool))
    (cond hasCondDesc visUp visDown : List Bool) (x : Nat) : Bool :=
  matShapeCheck adj n n &&
  vecShapeCheck cond n &&
  vecShapeCheck hasCondDesc n &&
  vecShapeCheck visUp n &&
  vecShapeCheck visDown n &&
  decide (x < n) &&
  backwardClosedCheck n adj cond hasCondDesc &&
  rangeAll n (fun p => !(matBGet adj p x) || boolGet visUp p) &&
  rangeAll n (fun c => !(matBGet adj x c) || boolGet visDown c) &&
  rangeAll n (fun v =>
    (!(boolGet visUp v && !(boolGet cond v)) ||
      (rangeAll n (fun p => !(matBGet adj p v) || boolGet visUp p) &&
       rangeAll n (fun c => !(matBGet adj v c) || boolGet visDown c))) &&
    (!(boolGet visDown v && !(boolGet cond v)) ||
      rangeAll n (fun c => !(matBGet adj v c) || boolGet visDown c)) &&
    (!(boolGet visDown v && boolGet hasCondDesc v) ||
      rangeAll n (fun p => !(matBGet adj p v) || boolGet visUp p)))

/-- Executable Bayes-Ball closed reachable table checker for d-separation.
    Enforces Pearl's disjointness convention `x, y ∉ cond` and `x, y < n, x ≠ y` at the checker
    boundary (note: `DSeparated` preserves its 2-conjunct shape and does not export
    `x, y ∉ cond`). -/
def dSepSeparatedCheck (n : Nat) (adj : List (List Bool))
    (cond hasCondDesc visUp visDown : List Bool) (x y : Nat) : Bool :=
  bayesBallTableCheck n adj cond hasCondDesc visUp visDown x &&
  decide (y < n) && decide (x ≠ y) &&
  !(boolGet cond x) && !(boolGet cond y) &&
  !(boolGet visUp y) && !(boolGet visDown y)

/-- Soundness Theorem:
    `dSepSeparatedCheck = true → DSeparated n adj x y cond`. -/
theorem dsep_separated_sound (n : Nat) (adj : List (List Bool))
    (cond hasCondDesc visUp visDown : List Bool) (x y : Nat)
    (h : dSepSeparatedCheck n adj cond hasCondDesc visUp visDown x y = true) :
    DSeparated n adj x y cond := by
  unfold dSepSeparatedCheck bayesBallTableCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, _, _, _, _, _, hbwd, hfirst_up, hfirst_down, hclosure, _, hxy0, _, _, hnyUp0, hnyDown0⟩
  have hxy : x ≠ y := of_decide_eq_true hxy0
  have hny_up : boolGet visUp y = false := by
    cases hv : boolGet visUp y <;> simp_all
  have hny_down : boolGet visDown y = false := by
    cases hv : boolGet visDown y <;> simp_all
  refine ⟨hxy, ?_⟩
  intro k trail dir ⟨hk, hbound, hedges, hinterior⟩ ht0 htk
  -- Prove invariant: for all 1 ≤ m ≤ k, dir m = true → visUp (trail m), dir m = false → visDown (trail m)
  have hinv : ∀ m, 0 < m → m ≤ k →
      (dir m = true → boolGet visUp (trail m) = true) ∧
      (dir m = false → boolGet visDown (trail m) = true) := by
    intro m hm hmk
    induction m with
    | zero => exact False.elim (Nat.lt_irrefl 0 hm)
    | succ j ih =>
      cases j with
      | zero =>
        -- Step 0 → 1 from x
        have he0 := hedges 0 hk
        rw [ht0] at he0
        constructor
        · intro hd1
          have h1 := rangeAll_sound n _ hfirst_up (trail 1) (hbound 1 hmk)
          rw [Bool.or_eq_true, he0.1 hd1] at h1
          rcases h1 with hf | hv
          · exact Bool.noConfusion hf
          · exact hv
        · intro hd1
          have h1 := rangeAll_sound n _ hfirst_down (trail 1) (hbound 1 hmk)
          rw [Bool.or_eq_true, he0.2 hd1] at h1
          rcases h1 with hf | hv
          · exact Bool.noConfusion hf
          · exact hv
      | succ j' =>
        -- Interior step (j'+1) → (j'+2)
        have hprev := ih (Nat.zero_lt_succ j') (by omega)
        have hint := hinterior (j' + 1) (Nat.zero_lt_succ j') (by omega)
        have he := hedges (j' + 1) (by omega)
        have hcv := rangeAll_sound n _ hclosure (trail (j' + 1)) (hbound (j' + 1) (by omega))
        rw [Bool.and_eq_true, Bool.and_eq_true] at hcv
        cases hdj : dir (j' + 1)
        · -- Arrived downward (`dir (j'+1) = false`): `visDown (trail (j'+1)) = true`
          have hvd := hprev.2 hdj
          constructor
          · -- Next step goes upward (`dir (j'+2) = true`): collider rule!
            intro hdn
            rcases hint.2.2 hdj hdn with ⟨c, hc, hcondc, hpathc⟩
            have hhcd : boolGet hasCondDesc (trail (j' + 1)) = true :=
              backwardClosed_sound n adj cond hasCondDesc hbwd (trail (j' + 1)) c
                (hbound (j' + 1) (by omega)) hc hcondc hpathc
            have hcol := hcv.2
            rw [Bool.or_eq_true, hvd, hhcd] at hcol
            rcases hcol with hf | hall
            · exact Bool.noConfusion hf
            · have hp := rangeAll_sound n _ hall (trail (j' + 2)) (hbound (j' + 2) hmk)
              rw [Bool.or_eq_true, he.1 hdn] at hp
              rcases hp with hf | hvu
              · exact Bool.noConfusion hf
              · exact hvu
          · -- Next step goes downward (`dir (j'+2) = false`): chain rule!
            intro hdn
            have hnc : boolGet cond (trail (j' + 1)) = false := hint.2.1 hdj hdn
            have hch := hcv.1.2
            rw [Bool.or_eq_true, hvd, hnc] at hch
            rcases hch with hf | hall
            · exact Bool.noConfusion hf
            · have hc := rangeAll_sound n _ hall (trail (j' + 2)) (hbound (j' + 2) hmk)
              rw [Bool.or_eq_true, he.2 hdn] at hc
              rcases hc with hf | hvd2
              · exact Bool.noConfusion hf
              · exact hvd2
        · -- Arrived upward (`dir (j'+1) = true`): `visUp (trail (j'+1)) = true`, non-collider!
          have hvu := hprev.1 hdj
          have hnc : boolGet cond (trail (j' + 1)) = false := hint.1 hdj
          have hup := hcv.1.1
          rw [Bool.or_eq_true, hvu, hnc] at hup
          rcases hup with hf | hall
          · exact Bool.noConfusion hf
          · rw [Bool.and_eq_true] at hall
            constructor
            · intro hdn
              have hp := rangeAll_sound n _ hall.1 (trail (j' + 2)) (hbound (j' + 2) hmk)
              rw [Bool.or_eq_true, he.1 hdn] at hp
              rcases hp with hf | hvu2
              · exact Bool.noConfusion hf
              · exact hvu2
            · intro hdn
              have hc := rangeAll_sound n _ hall.2 (trail (j' + 2)) (hbound (j' + 2) hmk)
              rw [Bool.or_eq_true, he.2 hdn] at hc
              rcases hc with hf | hvd2
              · exact Bool.noConfusion hf
              · exact hvd2
  have hfinal := hinv k hk (Nat.le_refl k)
  rw [htk] at hfinal
  cases hdk : dir k
  · have := hfinal.2 hdk; rw [hny_down] at this; exact Bool.noConfusion this
  · have := hfinal.1 hdk; rw [hny_up] at this; exact Bool.noConfusion this

/-! ### 4. Pearl's Backdoor Criterion -/

/-- Mutilated adjacency matrix `G_{\underline{x}}` obtained by deleting all outgoing edges from `x`. -/
def IsMutilatedAdj (n : Nat) (adj mutAdj : List (List Bool)) (x : Nat) : Prop :=
  ∀ u v, u < n → v < n →
    matBGet mutAdj u v = (if u = x then false else matBGet adj u v)

/-- Executable check that `mutAdj` equals `G_{\underline{x}}` with exact `n × n` shape checks. -/
private def isMutilatedAdjCheck (n : Nat) (adj mutAdj : List (List Bool)) (x : Nat) : Bool :=
  matShapeCheck adj n n &&
  matShapeCheck mutAdj n n &&
  rangeAll n (fun u =>
    rangeAll n (fun v =>
      decide (matBGet mutAdj u v = (if u = x then false else matBGet adj u v))))

/-- Genuine Pearl Backdoor Criterion specification (`Prop`):
    1. `x < n`, `y < n`, `x ≠ y`, and `(n, adj)` is a DAG;
    2. No node in `adjSet` is `x`, `y`, or a descendant of `x` in `adj`;
    3. `mutAdj` is the mutilated graph `G_{\underline{x}}`;
    4. `x` and `y` are d-separated in `mutAdj` given `adjSet`. -/
def SatisfiesBackdoor (n : Nat) (adj mutAdj : List (List Bool))
    (x y : Nat) (adjSet : List Bool) : Prop :=
  x < n ∧ y < n ∧ x ≠ y ∧
  IsDag n adj ∧
  IsMutilatedAdj n adj mutAdj x ∧
  (∀ z, z < n → boolGet adjSet z = true → z ≠ x ∧ z ≠ y ∧ ¬ IsDirPath n adj x z) ∧
  DSeparated n mutAdj x y adjSet

/-- Executable checker for Pearl's Backdoor Criterion. -/
def backdoorCheck (n : Nat) (adj mutAdj : List (List Bool))
    (topo rank : List Nat) (x y : Nat)
    (xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown : List Bool) : Bool :=
  decide (x < n) && decide (y < n) && decide (x ≠ y) &&
  boolGet xSeed x &&
  dagAcyclicCheck n adj topo rank &&
  isMutilatedAdjCheck n adj mutAdj x &&
  forwardClosedCheck n adj xSeed descX &&
  rangeAll n (fun z =>
    !(boolGet adjSet z) || (decide (z ≠ x) && decide (z ≠ y) && !(boolGet descX z))) &&
  dSepSeparatedCheck n mutAdj adjSet mutHasCondDesc mutVisUp mutVisDown x y

/-- Soundness Theorem:
    `backdoorCheck = true → SatisfiesBackdoor n adj mutAdj x y adjSet`. -/
theorem backdoor_sound (n : Nat) (adj mutAdj : List (List Bool))
    (topo rank : List Nat) (x y : Nat)
    (xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown : List Bool)
    (h : backdoorCheck n adj mutAdj topo rank x y xSeed adjSet descX
          mutHasCondDesc mutVisUp mutVisDown = true) :
    SatisfiesBackdoor n adj mutAdj x y adjSet := by
  unfold backdoorCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hx0, hy0, hxy0, hseedx, hdag0, hm, hdesc, hdisj, hdsep0⟩
  have hx : x < n := of_decide_eq_true hx0
  have hy : y < n := of_decide_eq_true hy0
  have hxy : x ≠ y := of_decide_eq_true hxy0
  have hdag := dag_acyclic_sound n adj topo rank hdag0
  have hmut : IsMutilatedAdj n adj mutAdj x := by
    unfold isMutilatedAdjCheck at hm
    rw [Bool.and_eq_true, Bool.and_eq_true] at hm
    intro u v hu hv
    have h1 := rangeAll_sound n _ hm.2 u hu
    have h2 := rangeAll_sound n _ h1 v hv
    exact of_decide_eq_true h2
  have hdsep := dsep_separated_sound n mutAdj adjSet mutHasCondDesc mutVisUp mutVisDown x y hdsep0
  refine ⟨hx, hy, hxy, hdag, hmut, ?_, hdsep⟩
  intro z hz hzin
  have h1 := rangeAll_sound n _ hdisj z hz
  rw [Bool.or_eq_true, hzin] at h1
  rcases h1 with hf | hok
  · exact Bool.noConfusion hf
  · rw [Bool.and_eq_true, Bool.and_eq_true] at hok
    refine ⟨of_decide_eq_true hok.1.1, of_decide_eq_true hok.1.2, ?_⟩
    intro hpath
    have hdz : boolGet descX z = true :=
      forwardClosed_sound n adj xSeed descX hdesc x z hx hz hseedx hpath
    rw [hdz] at hok
    exact Bool.noConfusion hok.2

/-! ### 5. Directed Cycle Refutation (`¬ IsDag`) -/

/-- Executable checker for a directed cycle `[v_0, ..., v_k]` with `k ≥ 1`, `v_0 = v_k`,
    and exact input shape checks. -/
def directedCycleCheck (n : Nat) (adj : List (List Bool)) (cycle : List Nat) (k : Nat) : Bool :=
  matShapeCheck adj n n &&
  vecShapeCheck cycle (k + 1) &&
  decide (0 < k) &&
  decide (natGet cycle 0 = natGet cycle k) &&
  rangeAll (k + 1) (fun i => decide (natGet cycle i < n)) &&
  rangeAll k (fun i => matBGet adj (natGet cycle i) (natGet cycle (i + 1)))

/-- Refutation Soundness Theorem:
    `directedCycleCheck = true → ¬ IsDag n adj` (refutation soundness companion to `dag_acyclic_sound`). -/
theorem directed_cycle_sound (n : Nat) (adj : List (List Bool)) (cycle : List Nat) (k : Nat)
    (h : directedCycleCheck n adj cycle k = true) :
    ¬ IsDag n adj := by
  unfold directedCycleCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at h
  have hk : 0 < k := of_decide_eq_true h.1.1.1.2
  have hloop : natGet cycle 0 = natGet cycle k := of_decide_eq_true h.1.1.2
  have hbound : ∀ i, i ≤ k → natGet cycle i < n := fun i hi =>
    of_decide_eq_true (rangeAll_sound (k + 1) _ h.1.2 i (Nat.lt_succ_of_le hi))
  have hsteps : ∀ i, i < k → matBGet adj (natGet cycle i) (natGet cycle (i + 1)) = true := fun i hi =>
    rangeAll_sound k _ h.2 i hi
  intro hdag
  exact hdag k (natGet cycle) hk ⟨hbound, hsteps⟩ hloop

/-! ### 6. Explicit Active Trail Witness (`¬ DSeparated`) & Minimal Backdoor Criterion -/

/-- Removes node `z` from boolean set `s`. -/
def removeNode (s : List Bool) (z : Nat) : List Bool :=
  s.set z false

/-- Executable check that `path` is a valid directed path of length `d` from `u` to a node in `cond`
    with exact input shape checks. -/
private def descPathCheck (n : Nat) (adj : List (List Bool)) (cond : List Bool)
    (u : Nat) (d : Nat) (path : List Nat) : Bool :=
  matShapeCheck adj n n &&
  vecShapeCheck cond n &&
  vecShapeCheck path (d + 1) &&
  decide (natGet path 0 = u) &&
  rangeAll (d + 1) (fun i => decide (natGet path i < n)) &&
  rangeAll d (fun i => matBGet adj (natGet path i) (natGet path (i + 1))) &&
  boolGet cond (natGet path d)

private theorem descPath_sound (n : Nat) (adj : List (List Bool)) (cond : List Bool)
    (u d : Nat) (path : List Nat)
    (h : descPathCheck n adj cond u d path = true) :
    ∃ c, c < n ∧ boolGet cond c = true ∧ IsDirPath n adj u c := by
  unfold descPathCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hp0 : natGet path 0 = u := of_decide_eq_true h.1.1.1.2
  have hbound : ∀ i, i ≤ d → natGet path i < n := fun i hi =>
    of_decide_eq_true (rangeAll_sound (d + 1) _ h.1.1.2 i (Nat.lt_succ_of_le hi))
  have hsteps : ∀ i, i < d → matBGet adj (natGet path i) (natGet path (i + 1)) = true := fun i hi =>
    rangeAll_sound d _ h.1.2 i hi
  exact ⟨natGet path d, hbound d (Nat.le_refl d), h.2, ⟨d, natGet path, ⟨hbound, hsteps⟩, hp0, rfl⟩⟩

/-- Witness proving an explicit Pearl active trail from `x` to `y` given `cond`
    with exact input/witness lengths (`colliderPaths` is ragged: empty `[]` at non-collider slots). -/
def activeTrailCheck (n : Nat) (adj : List (List Bool)) (cond : List Bool)
    (x y k : Nat) (trail : List Nat) (dir : List Bool)
    (colliderLens : List Nat) (colliderPaths : List (List Nat)) : Bool :=
  matShapeCheck adj n n &&
  vecShapeCheck cond n &&
  vecShapeCheck trail (k + 1) &&
  vecShapeCheck dir (k + 1) &&
  vecShapeCheck colliderLens k &&
  vecShapeCheck colliderPaths k &&
  decide (0 < k) &&
  decide (natGet trail 0 = x) &&
  decide (natGet trail k = y) &&
  rangeAll (k + 1) (fun i => decide (natGet trail i < n)) &&
  rangeAll k (fun i =>
    if boolGet dir (i + 1) then matBGet adj (natGet trail (i + 1)) (natGet trail i)
    else matBGet adj (natGet trail i) (natGet trail (i + 1))) &&
  rangeAll k (fun i =>
    if decide (i = 0) then true
    else if boolGet dir i then !(boolGet cond (natGet trail i))
    else if !(boolGet dir (i + 1)) then !(boolGet cond (natGet trail i))
    else descPathCheck n adj cond (natGet trail i) (natGet colliderLens i) (colliderPaths.getD i []))

/-- Refutation Soundness Theorem:
    `activeTrailCheck = true → ¬ DSeparated n adj x y cond`. -/
theorem active_trail_sound (n : Nat) (adj : List (List Bool)) (cond : List Bool)
    (x y k : Nat) (trail : List Nat) (dir : List Bool)
    (colliderLens : List Nat) (colliderPaths : List (List Nat))
    (h : activeTrailCheck n adj cond x y k trail dir colliderLens colliderPaths = true) :
    ¬ DSeparated n adj x y cond := by
  unfold activeTrailCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, _, _, _, _, _, hk0, ht0_0, htk0, hboundAll, hedgesAll, hintAll⟩
  have hk : 0 < k := of_decide_eq_true hk0
  have ht0 : natGet trail 0 = x := of_decide_eq_true ht0_0
  have htk : natGet trail k = y := of_decide_eq_true htk0
  have hbound : ∀ i, i ≤ k → natGet trail i < n := fun i hi =>
    of_decide_eq_true (rangeAll_sound (k + 1) _ hboundAll i (Nat.lt_succ_of_le hi))
  have hedges : ∀ i, i < k →
      (boolGet dir (i + 1) = true → matBGet adj (natGet trail (i + 1)) (natGet trail i) = true) ∧
      (boolGet dir (i + 1) = false → matBGet adj (natGet trail i) (natGet trail (i + 1)) = true) := by
    intro i hi
    have he := rangeAll_sound k _ hedgesAll i hi
    constructor
    · intro hdt; rw [hdt] at he; exact he
    · intro hdf; rw [hdf] at he; exact he
  have hinterior : ∀ i, 0 < i → i < k →
      (boolGet dir i = true → boolGet cond (natGet trail i) = false) ∧
      (boolGet dir i = false → boolGet dir (i + 1) = false → boolGet cond (natGet trail i) = false) ∧
      (boolGet dir i = false → boolGet dir (i + 1) = true →
        ∃ c, c < n ∧ boolGet cond c = true ∧ IsDirPath n adj (natGet trail i) c) := by
    intro i hi0 hik
    have hi_chk := rangeAll_sound k _ hintAll i hik
    have hne0 : decide (i = 0) = false := decide_eq_false (Nat.ne_of_gt hi0)
    rw [hne0] at hi_chk
    refine ⟨?_, ?_, ?_⟩
    · intro hdi
      rw [hdi] at hi_chk
      cases hc : boolGet cond (natGet trail i) <;> simp_all
    · intro hdi hdn
      rw [hdi, hdn] at hi_chk
      cases hc : boolGet cond (natGet trail i) <;> simp_all
    · intro hdi hdn
      rw [hdi, hdn] at hi_chk
      exact descPath_sound n adj cond (natGet trail i) (natGet colliderLens i) (colliderPaths.getD i []) hi_chk
  intro hdsep
  exact hdsep.2 k (natGet trail) (boolGet dir) ⟨hk, hbound, hedges, hinterior⟩ ht0 htk

/-- Genuine Inclusion-Minimal Backdoor Criterion (`Prop`):
    `adjSet` satisfies Pearl's Backdoor Criterion AND removing ANY single node `z ∈ adjSet`
    breaks d-separation in `G_{\underline{x}}` (in DAGs, pointwise irreducibility is equivalent
    to inclusion-minimality by Tian, Paz & Pearl, *Finding Minimal D-separators*, Corollary 2;
    note this is inclusion-minimal, distinct from minimum cardinality). -/
def MinimalBackdoor (n : Nat) (adj mutAdj : List (List Bool))
    (x y : Nat) (adjSet : List Bool) : Prop :=
  SatisfiesBackdoor n adj mutAdj x y adjSet ∧
  ∀ z, z < n → boolGet adjSet z = true →
    ¬ DSeparated n mutAdj x y (removeNode adjSet z)

/-- Executable checker for `MinimalBackdoor`: verifies `backdoorCheck`, outer length `n` on
    ragged witness arrays (`[]` at non-member slots), plus one explicit active trail per `z ∈ adjSet`. -/
def minimalBackdoorCheck (n : Nat) (adj mutAdj : List (List Bool))
    (topo rank : List Nat) (x y : Nat)
    (xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown : List Bool)
    (trailLens : List Nat) (trails : List (List Nat)) (dirs : List (List Bool))
    (colLens : List (List Nat)) (colPaths : List (List (List Nat))) : Bool :=
  vecShapeCheck trailLens n &&
  vecShapeCheck trails n &&
  vecShapeCheck dirs n &&
  vecShapeCheck colLens n &&
  vecShapeCheck colPaths n &&
  backdoorCheck n adj mutAdj topo rank x y xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown &&
  rangeAll n (fun z =>
    !(boolGet adjSet z) ||
    activeTrailCheck n mutAdj (removeNode adjSet z) x y
      (natGet trailLens z) (trails.getD z []) (dirs.getD z [])
      (colLens.getD z []) (colPaths.getD z []))

/-- Soundness Theorem for `MinimalBackdoor`. -/
theorem minimal_backdoor_sound (n : Nat) (adj mutAdj : List (List Bool))
    (topo rank : List Nat) (x y : Nat)
    (xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown : List Bool)
    (trailLens : List Nat) (trails : List (List Nat)) (dirs : List (List Bool))
    (colLens : List (List Nat)) (colPaths : List (List (List Nat)))
    (h : minimalBackdoorCheck n adj mutAdj topo rank x y xSeed adjSet descX
          mutHasCondDesc mutVisUp mutVisDown trailLens trails dirs colLens colPaths = true) :
    MinimalBackdoor n adj mutAdj x y adjSet := by
  unfold minimalBackdoorCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨backdoor_sound n adj mutAdj topo rank x y xSeed adjSet descX
    mutHasCondDesc mutVisUp mutVisDown h.1.2, ?_⟩
  intro z hz hzin
  have h1 := rangeAll_sound n _ h.2 z hz
  rw [Bool.or_eq_true, hzin] at h1
  rcases h1 with hf | hact
  · exact Bool.noConfusion hf
  · exact active_trail_sound n mutAdj (removeNode adjSet z) x y
      (natGet trailLens z) (trails.getD z []) (dirs.getD z [])
      (colLens.getD z []) (colPaths.getD z []) hact

/-! ### 7. Structural Intervention Distance (`SID = 0` Complete Pairwise Identification) -/

/-- Boolean parent-set indicator of node `i` in estimated DAG `adjH`. -/
def parentsSet (n : Nat) (adjH : List (List Bool)) (i : Nat) : List Bool :=
  (List.range n).map (fun z => matBGet adjH z i)

/-- Ordered pair `(i, j)` (`i ≠ j`) has its interventional distribution `P(X_j | do(X_i))`
    validly identified by `H`'s parent adjustment set `pa_H(i)` in true DAG `G`:
    either `pa_H(i)` satisfies Pearl's Backdoor Criterion in `G`, OR `j ∈ pa_H(i)` and `i`
    has no directed causal path to `j` in `G`. -/
def SidPairValid (n : Nat) (adjG adjH : List (List Bool)) (i j : Nat) : Prop :=
  (∃ mutG, SatisfiesBackdoor n adjG mutG i j (parentsSet n adjH i)) ∨
  (matBGet adjH j i = true ∧ ¬ IsDirPath n adjG i j)

/-- Exact `SID(G, H) = 0` specification (`Prop`): both `G` and `H` are DAGs and EVERY ordered
    pair `(i, j)` (`i ≠ j`) is validly identified by `pa_H(i)` in `G`. -/
def SidZero (n : Nat) (adjG adjH : List (List Bool)) : Prop :=
  IsDag n adjG ∧
  IsDag n adjH ∧
  ∀ i j, i < n → j < n → i ≠ j → SidPairValid n adjG adjH i j

private theorem bayesBallTable_dsep (n : Nat) (adj : List (List Bool))
    (cond hasCondDesc visUp visDown : List Bool) (x y : Nat)
    (htab : bayesBallTableCheck n adj cond hasCondDesc visUp visDown x = true)
    (hy : y < n) (hxy : x ≠ y)
    (hnxCond : (!boolGet cond x) = true) (hnyCond : (!boolGet cond y) = true)
    (hnyUp : (!boolGet visUp y) = true) (hnyDown : (!boolGet visDown y) = true) :
    DSeparated n adj x y cond := by
  apply dsep_separated_sound n adj cond hasCondDesc visUp visDown x y
  unfold dSepSeparatedCheck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨htab, decide_eq_true hy⟩, decide_eq_true hxy⟩, hnxCond⟩, hnyCond⟩, hnyUp⟩, hnyDown⟩

/-- Direct checker for `SID(G, H) = 0` with exact input/witness shape checks
    (structural traversal complexity `O(n⁴)` in CBV / up to `O(n⁵)` in kernel reduction,
    `O(n³)` witness space; for fast `O(n³)` time and `O(n)` witness space see `sidZeroSubgraphCheck`). -/
def sidZeroCheck (n : Nat) (adjG adjH : List (List Bool))
    (topoG rankG topoH rankH : List Nat)
    (mutGs : List (List (List Bool)))
    (xSeeds descXs hcds visUps visDowns : List (List Bool)) : Bool :=
  vecShapeCheck mutGs n &&
  matShapeCheck xSeeds n n &&
  matShapeCheck descXs n n &&
  matShapeCheck hcds n n &&
  matShapeCheck visUps n n &&
  matShapeCheck visDowns n n &&
  dagAcyclicCheck n adjG topoG rankG &&
  dagAcyclicCheck n adjH topoH rankH &&
  rangeAll n (fun i =>
    let seedI := xSeeds.getD i []
    let descI := descXs.getD i []
    let mutI := mutGs.getD i []
    let paI := parentsSet n adjH i
    let hcdI := hcds.getD i []
    let upI := visUps.getD i []
    let dnI := visDowns.getD i []
    let paOkI := rangeAll n (fun z =>
      !(boolGet paI z) || (decide (z ≠ i) && !(boolGet descI z)))
    boolGet seedI i &&
    forwardClosedCheck n adjG seedI descI &&
    rangeAll n (fun u =>
      rangeAll n (fun v =>
        decide (matBGet mutI u v = (if u = i then false else matBGet adjG u v)))) &&
    bayesBallTableCheck n mutI paI hcdI upI dnI i &&
    rangeAll n (fun j =>
      decide (i = j) ||
      (matBGet adjH j i && !(boolGet descI j)) ||
      (paOkI && !(boolGet paI j) && !(boolGet upI j) && !(boolGet dnI j))))

/-- Soundness Theorem for hoisted `SID(G, H) = 0`. -/
theorem sid_zero_sound (n : Nat) (adjG adjH : List (List Bool))
    (topoG rankG topoH rankH : List Nat)
    (mutGs : List (List (List Bool)))
    (xSeeds descXs hcds visUps visDowns : List (List Bool))
    (h : sidZeroCheck n adjG adjH topoG rankG topoH rankH mutGs xSeeds descXs hcds visUps visDowns = true) :
    SidZero n adjG adjH := by
  unfold sidZeroCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hdagG := dag_acyclic_sound n adjG topoG rankG h.1.1.2
  have hdagH := dag_acyclic_sound n adjH topoH rankH h.1.2
  refine ⟨hdagG, hdagH, ?_⟩
  intro i j hi hj hne
  have hi_chk := rangeAll_sound n _ h.2 i hi
  dsimp only at hi_chk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hi_chk
  have hseedi : boolGet (xSeeds.getD i []) i = true := hi_chk.1.1.1.1
  have hdesci := hi_chk.1.1.1.2
  have hmuti : IsMutilatedAdj n adjG (mutGs.getD i []) i := by
    intro u v hu hv
    have h1 := rangeAll_sound n _ hi_chk.1.1.2 u hu
    have h2 := rangeAll_sound n _ h1 v hv
    exact of_decide_eq_true h2
  have htab := hi_chk.1.2
  have hj_chk := rangeAll_sound n _ hi_chk.2 j hj
  rw [Bool.or_eq_true, Bool.or_eq_true] at hj_chk
  rcases hj_chk with (heq | hnocaus) | hbd
  · exact False.elim (hne (of_decide_eq_true heq))
  · rw [Bool.and_eq_true] at hnocaus
    refine Or.inr ⟨hnocaus.1, ?_⟩
    intro hpath
    have hd := forwardClosed_sound n adjG (xSeeds.getD i []) (descXs.getD i []) hdesci i j hi hj hseedi hpath
    rw [hd] at hnocaus
    exact Bool.noConfusion hnocaus.2
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hbd
    have hni_pa : (!boolGet (parentsSet n adjH i) i) = true := by
      have h1 := rangeAll_sound n _ hbd.1.1.1 i hi
      rw [Bool.or_eq_true] at h1
      rcases h1 with hnot | hok
      · exact hnot
      · rw [Bool.and_eq_true] at hok
        exact False.elim (of_decide_eq_true hok.1 rfl)
    refine Or.inl ⟨mutGs.getD i [], ?_⟩
    refine ⟨hi, hj, hne, hdagG, hmuti, ?_,
      bayesBallTable_dsep n (mutGs.getD i []) (parentsSet n adjH i)
        (hcds.getD i []) (visUps.getD i []) (visDowns.getD i []) i j
        htab hj hne hni_pa hbd.1.1.2 hbd.1.2 hbd.2⟩
    intro z hz hzin
    have h1 := rangeAll_sound n _ hbd.1.1.1 z hz
    rw [Bool.or_eq_true, hzin] at h1
    rcases h1 with hf | hok
    · exact Bool.noConfusion hf
    · rw [Bool.and_eq_true] at hok
      have hzj : z ≠ j := by
        intro heq; subst heq; rw [hzin] at hbd; exact Bool.noConfusion hbd.1.1.2
      refine ⟨of_decide_eq_true hok.1, hzj, ?_⟩
      intro hpath
      have hdz := forwardClosed_sound n adjG (xSeeds.getD i []) (descXs.getD i []) hdesci i z hi hz hseedi hpath
      rw [hdz] at hok
      exact Bool.noConfusion hok.2

/-! ### 8. Subgraph Equivalence for `SidZero` (cf. Peters & Bühlmann 2015, arXiv Prop. 7) -/

/-- Directed subgraph edge inclusion `G ⊆ H` on `[0, n)`. -/
def IsDirectedSubgraph (n : Nat) (adjG adjH : List (List Bool)) : Prop :=
  ∀ u v, u < n → v < n → matBGet adjG u v = true → matBGet adjH u v = true

private theorem boolGet_parentsSet (n : Nat) (adjH : List (List Bool)) (i z : Nat) (hz : z < n) :
    boolGet (parentsSet n adjH i) z = matBGet adjH z i := by
  unfold boolGet parentsSet
  simp [List.getD_eq_getElem?_getD, hz]

private theorem isDirPath_mono (n : Nat) (adjG adjH : List (List Bool))
    (hsub : IsDirectedSubgraph n adjG adjH) {u v : Nat}
    (hp : IsDirPath n adjG u v) : IsDirPath n adjH u v := by
  rcases hp with ⟨k, path, ⟨hbound, hsteps⟩, hp0, hpk⟩
  exact ⟨k, path, ⟨hbound, fun t ht => hsub _ _ (hbound t (by omega)) (hbound (t + 1) (by omega)) (hsteps t ht)⟩, hp0, hpk⟩

private theorem no_dirPath_of_parent_in_dag (n : Nat) (adjG adjH : List (List Bool))
    (hdagH : IsDag n adjH) (hsub : IsDirectedSubgraph n adjG adjH)
    {i z : Nat} (hi : i < n) (_hz : z < n) (hzi : matBGet adjH z i = true) :
    ¬ IsDirPath n adjG i z := by
  intro hpG
  rcases isDirPath_mono n adjG adjH hsub hpG with ⟨k, path, ⟨hbound, hsteps⟩, hp0, hpk⟩
  let cyc : Nat → Nat := fun t => if t ≤ k then path t else i
  have hcyc : IsDirPathLen n adjH (k + 1) cyc := by
    refine ⟨?_, ?_⟩
    · intro t ht
      dsimp only [cyc]
      by_cases htk : t ≤ k
      · simp only [htk, ↓reduceIte]; exact hbound t htk
      · simp only [htk, ↓reduceIte]; exact hi
    · intro t ht
      dsimp only [cyc]
      by_cases htk : t < k
      · have ht1 : t ≤ k := by omega
        have ht2 : t + 1 ≤ k := by omega
        simp only [ht1, ht2, ↓reduceIte]
        exact hsteps t htk
      · have hteq : t = k := by omega
        have ht1 : t ≤ k := by omega
        have ht2 : ¬ (t + 1 ≤ k) := by omega
        simp only [ht1, ht2, ↓reduceIte]
        rw [hteq, hpk]
        exact hzi
  have h0 : cyc 0 = i := by dsimp only [cyc]; simp [hp0]
  have hk1 : cyc (k + 1) = i := by dsimp only [cyc]; simp [Nat.not_succ_le_self]
  exact hdagH (k + 1) cyc (Nat.zero_lt_succ k) hcyc (h0.trans hk1.symm)

/-- Forward direction (`IsDag H ∧ G ⊆ H → SidZero G H`; also automatically implies `IsDag G`). -/
theorem sidZero_of_directedSubgraph (n : Nat) (adjG adjH : List (List Bool))
    (hdagH : IsDag n adjH) (hsub : IsDirectedSubgraph n adjG adjH) :
    SidZero n adjG adjH := by
  have hdagG : IsDag n adjG := by
    intro k path hk ⟨hbound, hsteps⟩ heq
    exact hdagH k path hk ⟨hbound, fun t ht =>
      hsub _ _ (hbound t (by omega)) (hbound (t + 1) (by omega)) (hsteps t ht)⟩ heq
  refine ⟨hdagG, hdagH, ?_⟩
  intro i j hi hj hne
  by_cases hji : matBGet adjH j i = true
  · exact Or.inr ⟨hji, no_dirPath_of_parent_in_dag n adjG adjH hdagH hsub hi hj hji⟩
  · have hji_f : matBGet adjH j i = false := by cases hb : matBGet adjH j i <;> simp_all
    let mutG : List (List Bool) :=
      (List.range n).map (fun u => (List.range n).map (fun v => if u = i then false else matBGet adjG u v))
    have hmut : IsMutilatedAdj n adjG mutG i := by
      intro u v hu hv
      dsimp only [mutG]
      simp only [matBGet, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hu, List.getElem?_range hv, Option.map_some, Option.getD_some]
    refine Or.inl ⟨mutG, hi, hj, hne, hdagG, hmut, ?_, ?_⟩
    · intro z hz hzin
      rw [boolGet_parentsSet n adjH i z hz] at hzin
      have hzi : z ≠ i := by
        intro heq; subst heq
        exact no_dirPath_of_parent_in_dag n adjG adjH hdagH hsub hz hz hzin
          ⟨0, fun _ => z, ⟨fun _ _ => hz, fun _ h0 => False.elim (Nat.not_lt_zero _ h0)⟩, rfl, rfl⟩
      have hzj : z ≠ j := by
        intro heq; subst heq; rw [hzin] at hji_f; exact Bool.noConfusion hji_f
      exact ⟨hzi, hzj, no_dirPath_of_parent_in_dag n adjG adjH hdagH hsub hi hz hzin⟩
    · refine ⟨hne, ?_⟩
      intro k trail dir ⟨hk, hbound, hedges, hinterior⟩ ht0 htk
      have he0 := hedges 0 hk
      rw [ht0] at he0
      cases hd1 : dir 1
      · have hdown := he0.2 hd1
        have hm0 := hmut i (trail 1) hi (hbound 1 (by omega))
        simp only [↓reduceIte] at hm0
        rw [hm0] at hdown
        exact Bool.noConfusion hdown
      · have hup := he0.1 hd1
        have ht1_lt : trail 1 < n := hbound 1 (by omega)
        have hm1 := hmut (trail 1) i ht1_lt hi
        have ht1_ne_i : trail 1 ≠ i := by
          intro heq; rw [heq] at hm1; simp only [↓reduceIte] at hm1
          rw [heq, hm1] at hup; exact Bool.noConfusion hup
        simp only [ht1_ne_i, ↓reduceIte] at hm1
        rw [hm1] at hup
        have hpaH : matBGet adjH (trail 1) i = true := hsub (trail 1) i ht1_lt hi hup
        by_cases hk1 : k = 1
        · rw [← hk1, htk] at hpaH
          rw [hpaH] at hji_f
          exact Bool.noConfusion hji_f
        · have hnc := (hinterior 1 (by omega) (by omega)).1 hd1
          rw [boolGet_parentsSet n adjH i (trail 1) ht1_lt, hpaH] at hnc
          exact Bool.noConfusion hnc

/-- Exact formal equivalence for `SidZero` (cf. Peters & Bühlmann 2015, arXiv Prop. 7):
    under `SidPairValid`'s two-branch backdoor/parent-non-descendant specification,
    `SidZero n adjG adjH ↔ IsDag n adjG ∧ IsDag n adjH ∧ IsDirectedSubgraph n adjG adjH`. -/
theorem sidZero_iff_directedSubgraph (n : Nat) (adjG adjH : List (List Bool)) :
    SidZero n adjG adjH ↔ IsDag n adjG ∧ IsDag n adjH ∧ IsDirectedSubgraph n adjG adjH := by
  constructor
  · rintro ⟨hdagG, hdagH, hpair⟩
    refine ⟨hdagG, hdagH, fun u v hu hv huvG => ?_⟩
    have huv_ne : u ≠ v := by
      intro heq; subst heq
      exact hdagG 1 (fun _ => u) (by omega)
        ⟨fun _ _ => hu, fun _ _ => huvG⟩ rfl
    rcases hpair v u hv hu huv_ne.symm with ⟨mutG, _, _, _, _, hmut, _, hdsep⟩ | ⟨huvH, _⟩
    · exfalso
      let trail : Nat → Nat := fun t => if t = 0 then v else u
      let dir : Nat → Bool := fun _ => true
      have hact : IsActiveTrail n mutG (parentsSet n adjH v) 1 trail dir := by
        refine ⟨by omega, ?_, ?_, fun _ h0 h1 => False.elim (by omega)⟩
        · intro t _; dsimp only [trail]; split <;> assumption
        · intro t ht
          have ht0 : t = 0 := by omega
          subst ht0
          dsimp only [trail, dir]
          refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
          have hm := hmut u v hu hv
          simp only [huv_ne, ↓reduceIte] at hm
          simpa [hm] using huvG
      exact hdsep.2 1 trail dir hact rfl rfl
    · exact huvH
  · rintro ⟨_, hdagH, hsub⟩
    exact sidZero_of_directedSubgraph n adjG adjH hdagH hsub

/-- Fast `O(n³)` time, `O(n)` witness-space checker for `SID(G, H) = 0` via subgraph inclusion
    (requires only `topoH, rankH` and edge inclusion `G ⊆ H`, eliminating `O(n³)` `mutGs` witnesses). -/
def sidZeroSubgraphCheck (n : Nat) (adjG adjH : List (List Bool))
    (topoH rankH : List Nat) : Bool :=
  matShapeCheck adjG n n &&
  dagAcyclicCheck n adjH topoH rankH &&
  rangeAll n (fun u => rangeAll n (fun v => !(matBGet adjG u v) || matBGet adjH u v))

/-- Soundness Theorem:
    `sidZeroSubgraphCheck = true → SidZero n adjG adjH`. -/
theorem sid_zero_subgraph_sound (n : Nat) (adjG adjH : List (List Bool))
    (topoH rankH : List Nat)
    (h : sidZeroSubgraphCheck n adjG adjH topoH rankH = true) :
    SidZero n adjG adjH := by
  unfold sidZeroSubgraphCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hdagH := dag_acyclic_sound n adjH topoH rankH h.1.2
  have hsub : IsDirectedSubgraph n adjG adjH := by
    intro u v hu hv huv
    have h1 := rangeAll_sound n _ (rangeAll_sound n _ h.2 u hu) v hv
    rw [Bool.or_eq_true, huv] at h1
    rcases h1 with hf | hh
    · exact Bool.noConfusion hf
    · exact hh
  exact sidZero_of_directedSubgraph n adjG adjH hdagH hsub

end WorldFold.GraphCausal
