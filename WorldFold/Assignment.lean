import WorldFold.Basic

/-!
  `WorldFold.Assignment` — Soundness theorem for Linear Sum Assignment
  (primal-dual certificate verifier for square and rectangular `nRows ≤ nCols`).

  Proves global optimality over ALL valid injective matchings `σ : 0..nRows-1 → 0..nCols-1`:
  `∀ σ, IsValidMatching nRows nCols σ → cost(matchStar) ≤ cost(σ)`.
-/

namespace WorldFold.Assignment

/-- A valid assignment maps each row `i < nRows` injectively to a column `σ i < nCols`. -/
def IsValidMatching (nRows nCols : Nat) (σ : Nat → Nat) : Prop :=
  (∀ i, i < nRows → σ i < nCols) ∧
  (∀ i1 i2, i1 < nRows → i2 < nRows → σ i1 = σ i2 → i1 = i2)

/-- Total cost of matching `σ` on cost matrix `cost` (`nRows × nCols`). -/
def matchingCost (nRows : Nat) (cost : List (List Int)) (σ : Nat → Nat) : Int :=
  rangeSum nRows (fun i => matGet cost i (σ i))

/-- Genuine global optimality proposition (`Prop`) over all valid matchings `σ`. -/
def AssignmentOptimal (nRows nCols : Nat) (cost : List (List Int)) (matchStar : List Nat) : Prop :=
  IsValidMatching nRows nCols (natGet matchStar) ∧
  ∀ σ : Nat → Nat, IsValidMatching nRows nCols σ →
    matchingCost nRows cost (natGet matchStar) ≤ matchingCost nRows cost σ

/-- Executable boolean checker for square & rectangular (`nRows ≤ nCols`) primal-dual assignment
    witness with exact input shape checks (rejects silent zero-padding). -/
def assignmentDualCheck (nRows nCols : Nat)
    (cost : List (List Int)) (matchStar : List Nat) (u v : List Int) : Bool :=
  matShapeCheck cost nRows nCols &&
  vecShapeCheck matchStar nRows &&
  vecShapeCheck u nRows &&
  vecShapeCheck v nCols &&
  decide (nRows ≤ nCols) &&
  -- 1. Valid injective matching
  rangeAll nRows (fun i => decide (natGet matchStar i < nCols)) &&
  rangeAll nRows (fun i1 =>
    rangeAll nRows (fun i2 =>
      decide (i1 = i2) || decide (natGet matchStar i1 ≠ natGet matchStar i2))) &&
  -- 2. Dual feasibility: u[i] + v[j] ≤ cost[i, j] (hoisting u[i] and cost[i])
  rangeAll nRows (fun i =>
    let ui := vecGet u i
    let row := cost.getD i []
    rangeAll nCols (fun j => decide (ui + vecGet v j ≤ vecGet row j))) &&
  -- 3. Complementary slackness on matched pairs: u[i] + v[matchStar[i]] = cost[i, matchStar[i]]
  rangeAll nRows (fun i =>
    decide (vecGet u i + vecGet v (natGet matchStar i) = matGet cost i (natGet matchStar i))) &&
  -- 4. Rectangular dual sign & unmatched column guard (for nRows < nCols):
  --    every column dual v[j] ≤ 0, and every unmatched column has v[j] = 0
  --    (short-circuit `v[j] = 0` first to avoid O(nRows) scan on unmatched columns)
  (!(decide (nRows < nCols)) ||
    (rangeAll nCols (fun j => decide (vecGet v j ≤ 0)) &&
     rangeAll nCols (fun j =>
       decide (vecGet v j = 0) ||
       rangeAny nRows (fun i => decide (natGet matchStar i = j)))))

private theorem rangeSum_erase_single : ∀ (n k : Nat) (f : Nat → Int),
    k < n →
    rangeSum n f = rangeSum n (fun j => if j = k then 0 else f j) + f k
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | m + 1, k, f, hk => by
    simp only [rangeSum]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · have hne : m ≠ k := Nat.ne_of_gt hlt
      simp only [hne, ↓reduceIte]
      have hrec := rangeSum_erase_single m k f hlt
      omega
    · subst heq
      simp only [↓reduceIte]
      have hsame : rangeSum k (fun j => if j = k then 0 else f j) = rangeSum k f := by
        apply rangeSum_congr
        intro j hj
        have hne : j ≠ k := Nat.ne_of_lt hj
        simp only [hne, ↓reduceIte]
      rw [hsame]
      omega

private theorem rangeSum_inj_le_of_nonneg : ∀ (m n : Nat) (f : Nat → Int) (σ : Nat → Nat),
    (∀ j, j < n → 0 ≤ f j) →
    IsValidMatching m n σ →
    rangeSum m (fun i => f (σ i)) ≤ rangeSum n f
  | 0, n, f, _, hnn, _ => by
    simp only [rangeSum]
    exact rangeSum_nonneg n f hnn
  | m + 1, n, f, σ, hnn, ⟨hbound, hinj⟩ => by
    simp only [rangeSum]
    let k := σ m
    have hk : k < n := hbound m (Nat.lt_succ_self m)
    let f' : Nat → Int := fun j => if j = k then 0 else f j
    have hf'_nn : ∀ j, j < n → 0 ≤ f' j := by
      intro j hj
      dsimp only [f']
      split
      · exact Int.le_refl 0
      · exact hnn j hj
    have hmatch_m : IsValidMatching m n σ :=
      ⟨fun i hi => hbound i (Nat.lt_succ_of_lt hi),
       fun i1 i2 h1 h2 heq => hinj i1 i2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) heq⟩
    have hih := rangeSum_inj_le_of_nonneg m n f' σ hf'_nn hmatch_m
    have hcongr : rangeSum m (fun i => f (σ i)) = rangeSum m (fun i => f' (σ i)) := by
      apply rangeSum_congr
      intro i hi
      dsimp only [f']
      have hne : σ i ≠ k := by
        intro heq
        have := hinj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) heq
        omega
      simp only [hne, ↓reduceIte]
    have herase := rangeSum_erase_single n k f hk
    rw [hcongr]
    dsimp only [f', k] at *
    omega

private theorem rangeSum_inj_ge_of_nonpos (m n : Nat) (f : Nat → Int) (σ : Nat → Nat)
    (hnp : ∀ j, j < n → f j ≤ 0) (hmatch : IsValidMatching m n σ) :
    rangeSum n f ≤ rangeSum m (fun i => f (σ i)) := by
  have hle := rangeSum_inj_le_of_nonneg m n (fun j => -f j) σ
    (fun j hj => by have := hnp j hj; omega) hmatch
  have hneg_sum : ∀ k (g : Nat → Int), rangeSum k (fun i => -g i) = -rangeSum k g := by
    intro k g
    induction k with
    | zero => simp [rangeSum]
    | succ r ih => simp only [rangeSum, ih]; omega
  rw [hneg_sum, hneg_sum] at hle
  omega

private theorem rangeSum_inj_eq_of_unmatched_zero : ∀ (m n : Nat) (f : Nat → Int) (σ : Nat → Nat),
    IsValidMatching m n σ →
    (∀ j, j < n → (∀ i, i < m → σ i ≠ j) → f j = 0) →
    rangeSum m (fun i => f (σ i)) = rangeSum n f
  | 0, n, f, _, _, hunm => by
    simp only [rangeSum]
    exact (rangeSum_zero n f (fun j hj => hunm j hj (fun i hi => False.elim (Nat.not_lt_zero _ hi)))).symm
  | m + 1, n, f, σ, ⟨hbound, hinj⟩, hunm => by
    simp only [rangeSum]
    let k := σ m
    have hk : k < n := hbound m (Nat.lt_succ_self m)
    let f' : Nat → Int := fun j => if j = k then 0 else f j
    have hmatch_m : IsValidMatching m n σ :=
      ⟨fun i hi => hbound i (Nat.lt_succ_of_lt hi),
       fun i1 i2 h1 h2 heq => hinj i1 i2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) heq⟩
    have hunm' : ∀ j, j < n → (∀ i, i < m → σ i ≠ j) → f' j = 0 := by
      intro j hj hno
      dsimp only [f']
      split
      · rfl
      · rename_i hne
        apply hunm j hj
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hno i hlt
        · rw [heq]; exact fun h => hne h.symm
    have hih := rangeSum_inj_eq_of_unmatched_zero m n f' σ hmatch_m hunm'
    have hcongr : rangeSum m (fun i => f (σ i)) = rangeSum m (fun i => f' (σ i)) := by
      apply rangeSum_congr
      intro i hi
      dsimp only [f']
      have hne : σ i ≠ k := by
        intro heq
        have := hinj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) heq
        omega
      simp only [hne, ↓reduceIte]
    have herase := rangeSum_erase_single n k f hk
    rw [hcongr, hih]
    dsimp only [f', k] at *
    omega

/-- Finite pigeonhole: any injective map `0..n-1 → 0..n-1` is surjective. -/
theorem inj_fin_surj : ∀ (n : Nat) (σ : Nat → Nat),
    IsValidMatching n n σ → ∀ j, j < n → ∃ i, i < n ∧ σ i = j
  | 0, _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | m + 1, σ, ⟨hbound, hinj⟩, j, hj => by
    by_cases hlast : ∃ i, i < m + 1 ∧ σ i = m
    · rcases hlast with ⟨i0, hi0, hsi0⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · -- Define σ' on 0..m-1 by swapping i0 and m
        let σ' : Nat → Nat := fun i => if i = i0 then σ m else σ i
        have hmatch' : IsValidMatching m m σ' := by
          refine ⟨?_, ?_⟩
          · intro i hi
            dsimp only [σ']
            split
            · rename_i heq
              have hne_m : i0 ≠ m := by omega
              have hval_ne : σ m ≠ m := by
                intro hsm
                have := hinj m i0 (Nat.lt_succ_self m) hi0 (hsm.trans hsi0.symm)
                exact hne_m this.symm
              have hlt := hbound m (Nat.lt_succ_self m)
              omega
            · rename_i hne
              have hval_ne : σ i ≠ m := by
                intro hsi
                have := hinj i i0 (Nat.lt_succ_of_lt hi) hi0 (hsi.trans hsi0.symm)
                exact hne this
              have hlt := hbound i (Nat.lt_succ_of_lt hi)
              omega
          · intro i1 i2 h1 h2 heq
            dsimp only [σ'] at heq
            by_cases c1 : i1 = i0 <;> by_cases c2 : i2 = i0
            · omega
            · simp only [c1, c2, ↓reduceIte] at heq
              have := hinj m i2 (Nat.lt_succ_self m) (Nat.lt_succ_of_lt h2) heq
              omega
            · simp only [c1, c2, ↓reduceIte] at heq
              have := hinj i1 m (Nat.lt_succ_of_lt h1) (Nat.lt_succ_self m) heq
              omega
            · simp only [c1, c2, ↓reduceIte] at heq
              exact hinj i1 i2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) heq
        rcases inj_fin_surj m σ' hmatch' j hjlt with ⟨i, hi, hsi⟩
        dsimp only [σ'] at hsi
        split at hsi
        · exact ⟨m, Nat.lt_succ_self m, hsi⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, hsi⟩
      · rw [hjeq]; exact ⟨i0, hi0, hsi0⟩
    · -- Impossible: σ maps 0..m injectively into 0..m-1!
      have hsub : IsValidMatching m m σ := by
        refine ⟨?_, fun i1 i2 h1 h2 heq =>
          hinj i1 i2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) heq⟩
        intro i hi
        have hlt := hbound i (Nat.lt_succ_of_lt hi)
        have hne : σ i ≠ m := fun heq => hlast ⟨i, Nat.lt_succ_of_lt hi, heq⟩
        omega
      have hsm_lt : σ m < m := by
        have hlt := hbound m (Nat.lt_succ_self m)
        have hne : σ m ≠ m := fun heq => hlast ⟨m, Nat.lt_succ_self m, heq⟩
        omega
      rcases inj_fin_surj m σ hsub (σ m) hsm_lt with ⟨i, hi, hsi⟩
      have := hinj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) hsi
      omega

/-- Soundness Theorem:
    `assignmentDualCheck = true → AssignmentOptimal nRows nCols cost matchStar`. -/
theorem assignment_dual_sound (nRows nCols : Nat)
    (cost : List (List Int)) (matchStar : List Nat) (u v : List Int)
    (h : assignmentDualCheck nRows nCols cost matchStar u v = true) :
    AssignmentOptimal nRows nCols cost matchStar := by
  unfold assignmentDualCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, _, _, _, hle0, hboundAll, hinjAll, hdualAll, hcsAll, hrect⟩
  have hle_rc : nRows ≤ nCols := of_decide_eq_true hle0
  have hbound_star : ∀ i, i < nRows → natGet matchStar i < nCols := fun i hi =>
    of_decide_eq_true (rangeAll_sound nRows _ hboundAll i hi)
  have hinj_star : ∀ i1 i2, i1 < nRows → i2 < nRows → natGet matchStar i1 = natGet matchStar i2 → i1 = i2 := by
    intro i1 i2 h1 h2 heq
    have hchk := rangeAll_sound nRows _ (rangeAll_sound nRows _ hinjAll i1 h1) i2 h2
    rw [Bool.or_eq_true] at hchk
    rcases hchk with he | hne
    · exact of_decide_eq_true he
    · exact False.elim (of_decide_eq_true hne heq)
  have hmatch_star : IsValidMatching nRows nCols (natGet matchStar) := ⟨hbound_star, hinj_star⟩
  have hdual : ∀ i j, i < nRows → j < nCols → vecGet u i + vecGet v j ≤ matGet cost i j := by
    intro i j hi hj
    exact of_decide_eq_true (rangeAll_sound nCols _ (rangeAll_sound nRows _ hdualAll i hi) j hj)
  have hcs : ∀ i, i < nRows → vecGet u i + vecGet v (natGet matchStar i) = matGet cost i (natGet matchStar i) := by
    intro i hi
    exact of_decide_eq_true (rangeAll_sound nRows _ hcsAll i hi)
  refine ⟨hmatch_star, ?_⟩
  intro σ hσ
  unfold matchingCost
  have hstar_eq : rangeSum nRows (fun i => matGet cost i (natGet matchStar i)) =
      rangeSum nRows (fun i => vecGet u i) + rangeSum nRows (fun i => vecGet v (natGet matchStar i)) := by
    rw [← rangeSum_add]
    apply rangeSum_congr
    intro i hi
    exact (hcs i hi).symm
  have hsig_ge : rangeSum nRows (fun i => vecGet u i) + rangeSum nRows (fun i => vecGet v (σ i)) ≤
      rangeSum nRows (fun i => matGet cost i (σ i)) := by
    rw [← rangeSum_add]
    apply rangeSum_le_rangeSum
    intro i hi
    exact hdual i (σ i) hi (hσ.1 i hi)
  have hv_le : rangeSum nRows (fun i => vecGet v (natGet matchStar i)) ≤
      rangeSum nRows (fun i => vecGet v (σ i)) := by
    rcases Nat.eq_or_lt_of_le hle_rc with heq_rc | hlt_rc
    · -- Square case: nRows = nCols, both matchStar and σ are bijections!
      subst heq_rc
      have h1 := rangeSum_inj_eq_of_unmatched_zero nRows nRows (vecGet v) (natGet matchStar) hmatch_star
        (fun j hj hno => by
          rcases inj_fin_surj nRows (natGet matchStar) hmatch_star j hj with ⟨i, hi, hsi⟩
          exact False.elim (hno i hi hsi))
      have h2 := rangeSum_inj_eq_of_unmatched_zero nRows nRows (vecGet v) σ hσ
        (fun j hj hno => by
          rcases inj_fin_surj nRows σ hσ j hj with ⟨i, hi, hsi⟩
          exact False.elim (hno i hi hsi))
      rw [h1, h2]
      exact Int.le_refl _
    · -- Rectangular case: nRows < nCols
      rw [Bool.or_eq_true, decide_eq_true hlt_rc] at hrect
      rcases hrect with hf | hguards
      · exact Bool.noConfusion hf
      · rw [Bool.and_eq_true] at hguards
        have hv_np : ∀ j, j < nCols → vecGet v j ≤ 0 := fun j hj =>
          of_decide_eq_true (rangeAll_sound nCols _ hguards.1 j hj)
        have hv_unm : ∀ j, j < nCols → (∀ i, i < nRows → natGet matchStar i ≠ j) → vecGet v j = 0 := by
          intro j hj hno
          have hchk := rangeAll_sound nCols _ hguards.2 j hj
          rw [Bool.or_eq_true] at hchk
          rcases hchk with hzero | hany
          · exact of_decide_eq_true hzero
          · rcases rangeAny_sound nRows _ hany with ⟨i, hi, hsi⟩
            exact False.elim (hno i hi (of_decide_eq_true hsi))
        have heq_all := rangeSum_inj_eq_of_unmatched_zero nRows nCols (vecGet v) (natGet matchStar) hmatch_star hv_unm
        have hge_all := rangeSum_inj_ge_of_nonpos nRows nCols (vecGet v) σ hv_np hσ
        omega
  omega

end WorldFold.Assignment
