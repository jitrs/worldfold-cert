# `worldfold` Audit Surface (`AUDIT_SURFACE.md`)

> Catalog of every public `Prop` specification and soundness theorem signature in `WorldFold`.
> **How to audit:** Proof bodies are verified by the Lean 4 kernel and replayed by `leanchecker`. Human audit focuses on the public `Prop` specifications below, paired with `sha256sum -c TCB_MANIFEST.sha256`, `lake build`, `lake build Examples`, and `lake env leanchecker WorldFold`.

- **Modules**: `21`
- **Dependencies & Verification**: Lean 4.33.0 `Init`/`Std` only, 0 Mathlib, 0 `sorry`, 0 `native_decide`.

---

## `Assignment` (`WorldFold/Assignment.lean`)

### Public `Prop` Specifications
- `def IsValidMatching (nRows nCols : Nat) (σ : Nat → Nat) : Prop`
- `def AssignmentOptimal (nRows nCols : Nat) (cost : List (List Int)) (matchStar : List Nat) : Prop`

### Public Soundness Theorems
- `theorem inj_fin_surj : ∀ (n : Nat) (σ : Nat → Nat), IsValidMatching n n σ → ∀ j, j < n → ∃ i, i < n ∧ σ i = j`
- `theorem assignment_dual_sound (nRows nCols : Nat) (cost : List (List Int)) (matchStar : List Nat) (u v : List Int) (h : assignmentDualCheck nRows nCols cost matchStar u v = true) : AssignmentOptimal nRows nCols cost matchStar`

## `Basic` (`WorldFold/Basic.lean`)

### Public `Prop` Specifications
- `def VecShape {α : Type} (v : List α) (n : Nat) : Prop`
- `def MatShape {α : Type} (m : List (List α)) (r c : Nat) : Prop`

### Public Soundness Theorems
- `theorem vecGet_headD (v : List Int) : v.headD 0 = vecGet v 0`
- `theorem vecGet_tail (v : List Int) (i : Nat) : vecGet v.tail i = vecGet v (i + 1)`
- `theorem vecGet_map_mul (D : Int) : ∀ (l : List Int) (i : Nat), vecGet (l.map (fun v => D * v)) i = D * vecGet l i`
- `theorem absDiffLe_sound {a b : Int} {tol : Nat} (h : absDiffLe a b tol = true) : -(tol : Int) ≤ a - b ∧ a - b ≤ (tol : Int)`
- `theorem rangeAll_sound : ∀ (n : Nat) (p : Nat → Bool), rangeAll n p = true → ∀ i, i < n → p i = true`
- `theorem rangeAny_sound : ∀ (n : Nat) (p : Nat → Bool), rangeAny n p = true → ∃ i, i < n ∧ p i = true`
- `theorem rangeSum_congr : ∀ (n : Nat) (f g : Nat → Int), (∀ i, i < n → f i = g i) → rangeSum n f = rangeSum n g`
- `theorem rangeSum_zero : ∀ (n : Nat) (f : Nat → Int), (∀ i, i < n → f i = 0) → rangeSum n f = 0`
- `theorem rangeSum_add : ∀ (n : Nat) (f g : Nat → Int), rangeSum n (fun i => f i + g i) = rangeSum n f + rangeSum n g`
- `theorem rangeSum_sub : ∀ (n : Nat) (f g : Nat → Int), rangeSum n (fun i => f i - g i) = rangeSum n f - rangeSum n g`
- `theorem rangeSum_mul_left : ∀ (n : Nat) (c : Int) (f : Nat → Int), rangeSum n (fun i => c * f i) = c * rangeSum n f`
- `theorem rangeSum_mul_right : ∀ (n : Nat) (f : Nat → Int) (c : Int), rangeSum n (fun i => f i * c) = rangeSum n f * c`
- `theorem rangeSum_swap : ∀ (m n : Nat) (f : Nat → Nat → Int), rangeSum m (fun i => rangeSum n (fun j => f i j)) = rangeSum n (fun j => rangeSum m (fun i => f i j))`
- `theorem rangeSum_nonneg : ∀ (n : Nat) (f : Nat → Int), (∀ i, i < n → 0 ≤ f i) → 0 ≤ rangeSum n f`
- `theorem rangeSum_nonpos : ∀ (n : Nat) (f : Nat → Int), (∀ i, i < n → f i ≤ 0) → rangeSum n f ≤ 0`
- `theorem rangeSum_le_rangeSum : ∀ (n : Nat) (f g : Nat → Int), (∀ i, i < n → f i ≤ g i) → rangeSum n f ≤ rangeSum n g`
- `theorem rangeSum_pos_of_nonneg_and_exists_pos : ∀ (n : Nat) (f : Nat → Int), (∀ i, i < n → 0 ≤ f i) → (∃ i, i < n ∧ 0 < f i) → 0 < rangeSum n f`
- `theorem rangeSum_single : ∀ (n m : Nat) (f : Nat → Int), m < n → (∀ i, i < n → i ≠ m → f i = 0) → rangeSum n f = f m`
- `theorem exists_max_nonzero : ∀ (n : Nat) (x : Nat → Int), (∃ i, i < n ∧ x i ≠ 0) → ∃ m, m < n ∧ x m ≠ 0 ∧ ∀ i, m < i → i < n → x i = 0`
- `theorem int_sq_nonneg (z : Int) : 0 ≤ z * z`
- `theorem int_sq_pos_of_ne_zero {z : Int} (hz : z ≠ 0) : 0 < z * z`
- `theorem rangeSum_const : ∀ (n : Nat) (c : Int), rangeSum n (fun _ => c) = (n : Int) * c`
- `theorem rangeSum_succ_head (k : Nat) (f : Nat → Int) : rangeSum (k + 1) f = f 0 + rangeSum k (fun i => f (i + 1))`
- `theorem dotPrefix_eq_rangeSum : ∀ (n : Nat) (a b : List Int), dotPrefix n a b = rangeSum n (fun i => vecGet a i * vecGet b i)`
- `theorem matGet_transposeIntMat (rows cols : Nat) (M : List (List Int)) (j i : Nat) (hj : j < cols) (hi : i < rows) : matGet (transposeIntMat rows cols M) j i = matGet M i j`
- `theorem vecShape_sound {α : Type} (v : List α) (n : Nat) (h : vecShapeCheck v n = true) : VecShape v n`
- `theorem matShape_sound {α : Type} (m : List (List α)) (r c : Nat) (h : matShapeCheck m r c = true) : MatShape m r c`

## `BitExact` (`WorldFold/BitExact.lean`)

### Public `Prop` Specifications
- `def IntervalsDisjoint (n : Nat) (starts stops : List Nat) (totalBytes : Nat) : Prop`

### Public Soundness Theorems
- `theorem intervalsDisjoint_sound (n : Nat) (starts stops : List Nat) (totalBytes : Nat) (h : intervalsDisjointCheck n starts stops totalBytes = true) : IntervalsDisjoint n starts stops totalBytes`

## `CausalPit` (`WorldFold/CausalPit.lean`)

### Public `Prop` Specifications
- `def PitZeroLookahead (n m : Nat) (eventTime horizon availTime : List Int) (used : List Nat) (decisionTime : Int) : Prop`
- `def PurgedSplitSpec (n nTrain nTest : Nat) (timestamps : List Int) (trainIdx testIdx : List Nat) (purgeGap : Int) : Prop`
- `def DidEstimatorSpec (yT1 yT0 yC1 yC0 tauDid : Int) : Prop`
- `def IvWaldSpec (num den betaIv scale : Int) (tol : Nat) : Prop`
- `def CausalPropagationSpec (n : Nat) (sendTime recvTime : List Int) (msgs : List NetworkGraph.WEdge) : Prop`

### Public Soundness Theorems
- `theorem pit_barrier_sound (n m : Nat) (eventTime horizon availTime : List Int) (used : List Nat) (decisionTime : Int) (h : pitBarrierCheck n m eventTime horizon availTime used decisionTime = true) : PitZeroLookahead n m eventTime horizon availTime used decisionTime`
- `theorem purged_split_sound (n nTrain nTest : Nat) (timestamps : List Int) (trainIdx testIdx : List Nat) (purgeGap : Int) (h : purgedSplitCheck n nTrain nTest timestamps trainIdx testIdx purgeGap = true) : PurgedSplitSpec n nTrain nTest timestamps trainIdx testIdx purgeGap`
- `theorem did_estimator_sound (yT1 yT0 yC1 yC0 tauDid : Int) (h : didEstimatorCheck yT1 yT0 yC1 yC0 tauDid = true) : DidEstimatorSpec yT1 yT0 yC1 yC0 tauDid`
- `theorem iv_wald_sound (num den betaIv scale : Int) (tol : Nat) (h : ivWaldCheck num den betaIv scale tol = true) : IvWaldSpec num den betaIv scale tol`
- `theorem causal_propagation_sound (n : Nat) (sendTime recvTime : List Int) (rank : List Nat) (msgs : List NetworkGraph.WEdge) (h : causalPropagationCheck n sendTime recvTime rank msgs = true) : CausalPropagationSpec n sendTime recvTime msgs`

## `Cholesky` (`WorldFold/Cholesky.lean`)

### Public `Prop` Specifications
- `def IsLowerTriangular (n : Nat) (L : List (List Int)) : Prop`
- `def HasPosDiag (n : Nat) (L : List (List Int)) : Prop`
- `def ResidualBound (n : Nat) (A L : List (List Int)) (scale : Int) (tol : Nat) : Prop`
- `def IsPositiveDefiniteLLT (n : Nat) (L : List (List Int)) : Prop`
- `def CholeskySpdSpec (n : Nat) (A L : List (List Int)) (scale : Int) (tol : Nat) : Prop`
- `def LdlExactPdSpec (n : Nat) (A L : List (List Int)) (D : List Int) (scale : Int) : Prop`

### Public Soundness Theorems
- `theorem quadFormLLT_eq_sum_sq (n : Nat) (L : List (List Int)) (x : Nat → Int) : quadFormLLT n L x = rangeSum n (fun p => rangeSum n (fun i => matGet L i p * x i) * rangeSum n (fun j => matGet L j p * x j))`
- `theorem quadFormLLT_nonneg (n : Nat) (L : List (List Int)) (x : Nat → Int) : 0 ≤ quadFormLLT n L x`
- `theorem llt_positive_definite (n : Nat) (L : List (List Int)) (hlt : IsLowerTriangular n L) (hdiag : HasPosDiag n L) : IsPositiveDefiniteLLT n L`
- `theorem cholesky_spd_sound (n : Nat) (A L : List (List Int)) (scale : Int) (tol : Nat) (h : choleskySpdCheck n A L scale tol = true) : CholeskySpdSpec n A L scale tol`
- `theorem cholesky_exact_A_pd (n : Nat) (A L : List (List Int)) (scale : Int) (hspec : CholeskySpdSpec n A L scale 0) : ∀ x : Nat → Int, (∃ i, i < n ∧ x i ≠ 0) → 0 < quadFormA n A x`
- `theorem cholesky_exact_A_symm (n : Nat) (A L : List (List Int)) (scale : Int) (hspec : CholeskySpdSpec n A L scale 0) : ∀ i j, i < n → j < n → matGet A i j = matGet A j i`
- `theorem ldl_exact_pd_sound (n : Nat) (A L : List (List Int)) (D : List Int) (scale : Int) (h : ldlExactPdCheck n A L D scale = true) : LdlExactPdSpec n A L D scale`
- `theorem ldl_exact_A_symm (n : Nat) (A L : List (List Int)) (D : List Int) (scale : Int) (hspec : LdlExactPdSpec n A L D scale) : ∀ i j, i < n → j < n → matGet A i j = matGet A j i`

## `Compose` (`WorldFold/Compose.lean`)

### Public `Prop` Specifications
- `def ChainedCert {α : Type} (P Q : Prop) (outA inB : α) : Prop`
- `def ChainedCertDep {α : Type} (P Q : α → Prop) (outA inB : α) : Prop`
- `def ChainedCert3 {α β : Type} (P Q R : Prop) (outA inB : α) (outB inC : β) : Prop`
- `def ChainedCert3Dep {α β : Type} (P : α → Prop) (Q : α → β → Prop) (R : β → Prop) (outA inB : α) (outB inC : β) : Prop`
- `def AbsErrLe (a b : Int) (eps : Nat) : Prop`
- `def IsLipschitzInt (f : Int → Int) (L : Nat) : Prop`
- `def VecInfErrLe (n : Nat) (u v : List Int) (eps : Nat) : Prop`

### Public Soundness Theorems
- `theorem chain_certs {α : Type} {P Q : Prop} {outA inB : α} (hP : P) (hBridge : outA = inB) (hQ : Q) : ChainedCert P Q outA inB`
- `theorem chain_certs_dep {α : Type} {P Q : α → Prop} {outA inB : α} (hP : P outA) (hBridge : outA = inB) (hQ : Q inB) : ChainedCertDep P Q outA inB`
- `theorem chain_certs3 {α β : Type} {P Q R : Prop} {outA inB : α} {outB inC : β} (hP : P) (hAB : outA = inB) (hQ : Q) (hBC : outB = inC) (hR : R) : ChainedCert3 P Q R outA inB outB inC`
- `theorem chain_certs3_dep {α β : Type} {P : α → Prop} {Q : α → β → Prop} {R : β → Prop} {outA inB : α} {outB inC : β} (hP : P outA) (hAB : outA = inB) (hQ : Q inB outB) (hBC : outB = inC) (hR : R inC) : ChainedCert3Dep P Q R outA inB outB inC`
- `theorem absErrLe_iff_absDiffInt_le {a b : Int} {eps : Nat} : AbsErrLe a b eps ↔ absDiffInt a b ≤ (eps : Int)`
- `theorem error_budget_add {a b c : Int} {eps1 eps2 : Nat} (h1 : AbsErrLe a b eps1) (h2 : AbsErrLe b c eps2) : AbsErrLe a c (eps1 + eps2)`
- `theorem error_budget_lipschitz {f : Int → Int} {x xStar y : Int} {L eps1 eps2 : Nat} (hStageA : AbsErrLe x xStar eps1) (hLip : IsLipschitzInt f L) (hStageB : AbsErrLe y (f x) eps2) : AbsErrLe y (f xStar) (L * eps1 + eps2)`
- `theorem vec_error_budget_add {n : Nat} {u v w : List Int} {eps1 eps2 : Nat} (h1 : VecInfErrLe n u v eps1) (h2 : VecInfErrLe n v w eps2) : VecInfErrLe n u w (eps1 + eps2)`

## `ConformalPava` (`WorldFold/ConformalPava.lean`)

### Public `Prop` Specifications
- `def ConformalCoverageSpec (n : Nat) (scores weights : List Int) (yHat q alphaNum alphaDen : Int) : Prop`
- `def PavaGlobalOpt (n : Nat) (w y f : List Int) : Prop`
- `def PavaGlobalOptRat (n : Nat) (w y f : List Int) : Prop`

### Public Soundness Theorems
- `theorem conformal_coverage_sound (n : Nat) (scores weights : List Int) (yHat q alphaNum alphaDen : Int) (h : conformalCoverageCheck n scores weights q alphaNum alphaDen = true) : ConformalCoverageSpec n scores weights yHat q alphaNum alphaDen`
- `theorem pava_global_opt_sound_rat (n : Nat) (w y f : List Int) (h : pavaKktCheck n w y f = true) : PavaGlobalOptRat n w y f`
- `theorem pava_global_opt_sound (n : Nat) (w y f : List Int) (h : pavaKktCheck n w y f = true) : PavaGlobalOpt n w y f`

## `Conservation` (`WorldFold/Conservation.lean`)

### Public `Prop` Specifications
- `def LedgerConserved (n T : Nat) (balances extFlow : List (List Int)) (postings : List (List Posting)) : Prop`

### Public Soundness Theorems
- `theorem ledger_conserved_sound (n T : Nat) (balances extFlow : List (List Int)) (postings : List (List Posting)) (h : ledgerConservedCheck n T balances extFlow postings = true) : LedgerConserved n T balances extFlow postings`
- `theorem ledger_net_zero_ext_invariant (n T : Nat) (balances extFlow : List (List Int)) (postings : List (List Posting)) (hcons : LedgerConserved n T balances extFlow postings) (hnetZero : ∀ t, t < T → totalExtFlow n extFlow t = 0) : ∀ t, t ≤ T → totalBalance n balances t = totalBalance n balances 0`
- `theorem ledger_closed_invariant (n T : Nat) (balances extFlow : List (List Int)) (postings : List (List Posting)) (hcons : LedgerConserved n T balances extFlow postings) (hclosed : ∀ t i, t < T → i < n → matGet extFlow t i = 0) : ∀ t, t ≤ T → totalBalance n balances t = totalBalance n balances 0`

## `Crps` (`WorldFold/Crps.lean`)

### Public `Prop` Specifications
- `def CrpsSpec (m : Nat) (x : List Int) (y : Int) : Prop`

### Public Soundness Theorems
- `theorem sorted_spread_eq_pairAbsSum : ∀ (m : Nat) (x : List Int), IsNonDecreasing m x → sortedSpreadSum m x = pairAbsSum m x`
- `theorem crps_nonneg (m : Nat) (x : List Int) (y : Int) : 0 ≤ crpsScaled m x y`
- `theorem crps_sound (m : Nat) (x : List Int) (y : Int) (h : crpsCheck m x = true) : CrpsSpec m x y`

## `Farkas` (`WorldFold/Farkas.lean`)

### Public `Prop` Specifications
- `def FarkasInfeasible (n mIn mEq : Nat) (hIneq hEq : List (List Int)) : Prop`

### Public Soundness Theorems
- `theorem farkas_infeasible_sound (n mIn mEq : Nat) (hIneq hEq : List (List Int)) (lam nu : List Int) (h : farkasInfeasibleCheck n mIn mEq hIneq hEq lam nu = true) : FarkasInfeasible n mIn mEq hIneq hEq`
- `theorem farkas_infeasible_rat (n mIn mEq : Nat) (hIneq hEq : List (List Int)) (hinf : FarkasInfeasible n mIn mEq hIneq hEq) : ∀ (D : Int) (u : Nat → Int), 0 < D → (∀ j, j < n → 0 < u j) → (∀ k, k < mIn → rangeSum n (fun j => matGet hIneq k j * u j) ≤ 0) → (∀ k, k < mEq → rangeSum n (fun j => matGet hEq k j * u j) = 0) → False`

## `GraphCausal` (`WorldFold/GraphCausal.lean`)

### Public `Prop` Specifications
- `def IsDirPathLen (n : Nat) (adj : List (List Bool)) (k : Nat) (path : Nat → Nat) : Prop`
- `def IsDirPath (n : Nat) (adj : List (List Bool)) (u v : Nat) : Prop`
- `def IsDag (n : Nat) (adj : List (List Bool)) : Prop`
- `def IsActiveTrail (n : Nat) (adj : List (List Bool)) (cond : List Bool) (k : Nat) (trail : Nat → Nat) (dir : Nat → Bool) : Prop`
- `def DSeparated (n : Nat) (adj : List (List Bool)) (x y : Nat) (cond : List Bool) : Prop`
- `def IsMutilatedAdj (n : Nat) (adj mutAdj : List (List Bool)) (x : Nat) : Prop`
- `def SatisfiesBackdoor (n : Nat) (adj mutAdj : List (List Bool)) (x y : Nat) (adjSet : List Bool) : Prop`
- `def MinimalBackdoor (n : Nat) (adj mutAdj : List (List Bool)) (x y : Nat) (adjSet : List Bool) : Prop`
- `def SidPairValid (n : Nat) (adjG adjH : List (List Bool)) (i j : Nat) : Prop`
- `def SidZero (n : Nat) (adjG adjH : List (List Bool)) : Prop`
- `def IsDirectedSubgraph (n : Nat) (adjG adjH : List (List Bool)) : Prop`

### Public Soundness Theorems
- `theorem dag_acyclic_sound (n : Nat) (adj : List (List Bool)) (topo rank : List Nat) (h : dagAcyclicCheck n adj topo rank = true) : IsDag n adj`
- `theorem forwardClosed_sound (n : Nat) (adj : List (List Bool)) (seed closed : List Bool) (h : forwardClosedCheck n adj seed closed = true) : ∀ u v, u < n → v < n → boolGet seed u = true → IsDirPath n adj u v → boolGet closed v = true`
- `theorem backwardClosed_sound (n : Nat) (adj : List (List Bool)) (seed closed : List Bool) (h : backwardClosedCheck n adj seed closed = true) : ∀ u v, u < n → v < n → boolGet seed v = true → IsDirPath n adj u v → boolGet closed u = true`
- `theorem dsep_separated_sound (n : Nat) (adj : List (List Bool)) (cond hasCondDesc visUp visDown : List Bool) (x y : Nat) (h : dSepSeparatedCheck n adj cond hasCondDesc visUp visDown x y = true) : DSeparated n adj x y cond`
- `theorem backdoor_sound (n : Nat) (adj mutAdj : List (List Bool)) (topo rank : List Nat) (x y : Nat) (xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown : List Bool) (h : backdoorCheck n adj mutAdj topo rank x y xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown = true) : SatisfiesBackdoor n adj mutAdj x y adjSet`
- `theorem directed_cycle_sound (n : Nat) (adj : List (List Bool)) (cycle : List Nat) (k : Nat) (h : directedCycleCheck n adj cycle k = true) : ¬ IsDag n adj`
- `theorem active_trail_sound (n : Nat) (adj : List (List Bool)) (cond : List Bool) (x y k : Nat) (trail : List Nat) (dir : List Bool) (colliderLens : List Nat) (colliderPaths : List (List Nat)) (h : activeTrailCheck n adj cond x y k trail dir colliderLens colliderPaths = true) : ¬ DSeparated n adj x y cond`
- `theorem minimal_backdoor_sound (n : Nat) (adj mutAdj : List (List Bool)) (topo rank : List Nat) (x y : Nat) (xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown : List Bool) (trailLens : List Nat) (trails : List (List Nat)) (dirs : List (List Bool)) (colLens : List (List Nat)) (colPaths : List (List (List Nat))) (h : minimalBackdoorCheck n adj mutAdj topo rank x y xSeed adjSet descX mutHasCondDesc mutVisUp mutVisDown trailLens trails dirs colLens colPaths = true) : MinimalBackdoor n adj mutAdj x y adjSet`
- `theorem sid_zero_sound (n : Nat) (adjG adjH : List (List Bool)) (topoG rankG topoH rankH : List Nat) (mutGs : List (List (List Bool))) (xSeeds descXs hcds visUps visDowns : List (List Bool)) (h : sidZeroCheck n adjG adjH topoG rankG topoH rankH mutGs xSeeds descXs hcds visUps visDowns = true) : SidZero n adjG adjH`
- `theorem sidZero_of_directedSubgraph (n : Nat) (adjG adjH : List (List Bool)) (hdagH : IsDag n adjH) (hsub : IsDirectedSubgraph n adjG adjH) : SidZero n adjG adjH`
- `theorem sidZero_iff_directedSubgraph (n : Nat) (adjG adjH : List (List Bool)) : SidZero n adjG adjH ↔ IsDag n adjG ∧ IsDag n adjH ∧ IsDirectedSubgraph n adjG adjH`
- `theorem sid_zero_subgraph_sound (n : Nat) (adjG adjH : List (List Bool)) (topoH rankH : List Nat) (h : sidZeroSubgraphCheck n adjG adjH topoH rankH = true) : SidZero n adjG adjH`

## `Ieee754` (`WorldFold/Ieee754.lean`)

### Public `Prop` Specifications
- `def DyadicAligned (isFinite : Bool) (decoded : Int × Int) (eBase : Int) (scaledVal : Int) : Prop`
- `def F64Aligned (eBase : Int) (bits : UInt64) (scaledVal : Int) : Prop`
- `def F64VecBridge (n : Nat) (eBase : Int) (rawBits : List UInt64) (scaledVec : List Int) : Prop`
- `def F64MatBridge (m n : Nat) (eBase : Int) (rawBits : List (List UInt64)) (scaledMat : List (List Int)) : Prop`
- `def F32Aligned (eBase : Int) (bits : UInt32) (scaledVal : Int) : Prop`
- `def F32VecBridge (n : Nat) (eBase : Int) (rawBits : List UInt32) (scaledVec : List Int) : Prop`
- `def F32MatBridge (m n : Nat) (eBase : Int) (rawBits : List (List UInt32)) (scaledMat : List (List Int)) : Prop`

### Public Soundness Theorems
- `theorem f64_bit_decomposition (bits : UInt64) : f64Sign bits = decide (bits.toNat / 2 ^ 63 = 1) ∧ f64ExpBits bits = (bits.toNat / 2 ^ 52) % 2048 ∧ f64FracBits bits = bits.toNat % 2 ^ 52 ∧ bits.toNat = (if f64Sign bits then 2 ^ 63 else 0) + f64ExpBits bits * 2 ^ 52 + f64FracBits bits`
- `theorem f64Aligned_sound (eBase : Int) (bits : UInt64) (scaledVal : Int) (h : f64AlignedCheck eBase bits scaledVal = true) : F64Aligned eBase bits scaledVal`
- `theorem decodeF64_spec (bits : UInt64) : let u : Nat := bits.toNat let s : Nat := u / 2 ^ 63 let eb : Nat := (u / 2 ^ 52) % 2048 let fb : Nat := u % 2 ^ 52 let mag : Nat := if eb = 0 then fb else 2 ^ 52 + fb let exp2 : Int := if eb = 0 then -1074 else (eb : Int) - 1075 decodeF64 bits = (if s = 1 then -(mag : Int) else (mag : Int), exp2)`
- `theorem decodeF64?_spec (bits : UInt64) : let u : Nat := bits.toNat let s : Nat := u / 2 ^ 63 let eb : Nat := (u / 2 ^ 52) % 2048 let fb : Nat := u % 2 ^ 52 let mag : Nat := if eb = 0 then fb else 2 ^ 52 + fb let exp2 : Int := if eb = 0 then -1074 else (eb : Int) - 1075 decodeF64? bits = if eb < 2047 then some (if s = 1 then -(mag : Int) else (mag : Int), exp2) else none`
- `theorem f64VecBridge_sound (n : Nat) (eBase : Int) (rawBits : List UInt64) (scaledVec : List Int) (h : f64VecBridgeCheck n eBase rawBits scaledVec = true) : F64VecBridge n eBase rawBits scaledVec`
- `theorem f64MatBridge_sound (m n : Nat) (eBase : Int) (rawBits : List (List UInt64)) (scaledMat : List (List Int)) (h : f64MatBridgeCheck m n eBase rawBits scaledMat = true) : F64MatBridge m n eBase rawBits scaledMat`
- `theorem f32_bit_decomposition (bits : UInt32) : f32Sign bits = decide (bits.toNat / 2 ^ 31 = 1) ∧ f32ExpBits bits = (bits.toNat / 2 ^ 23) % 256 ∧ f32FracBits bits = bits.toNat % 2 ^ 23 ∧ bits.toNat = (if f32Sign bits then 2 ^ 31 else 0) + f32ExpBits bits * 2 ^ 23 + f32FracBits bits`
- `theorem f32Aligned_sound (eBase : Int) (bits : UInt32) (scaledVal : Int) (h : f32AlignedCheck eBase bits scaledVal = true) : F32Aligned eBase bits scaledVal`
- `theorem decodeF32_spec (bits : UInt32) : let u : Nat := bits.toNat let s : Nat := u / 2 ^ 31 let eb : Nat := (u / 2 ^ 23) % 256 let fb : Nat := u % 2 ^ 23 let mag : Nat := if eb = 0 then fb else 2 ^ 23 + fb let exp2 : Int := if eb = 0 then -149 else (eb : Int) - 150 decodeF32 bits = (if s = 1 then -(mag : Int) else (mag : Int), exp2)`
- `theorem decodeF32?_spec (bits : UInt32) : let u : Nat := bits.toNat let s : Nat := u / 2 ^ 31 let eb : Nat := (u / 2 ^ 23) % 256 let fb : Nat := u % 2 ^ 23 let mag : Nat := if eb = 0 then fb else 2 ^ 23 + fb let exp2 : Int := if eb = 0 then -149 else (eb : Int) - 150 decodeF32? bits = if eb < 255 then some (if s = 1 then -(mag : Int) else (mag : Int), exp2) else none`
- `theorem f32VecBridge_sound (n : Nat) (eBase : Int) (rawBits : List UInt32) (scaledVec : List Int) (h : f32VecBridgeCheck n eBase rawBits scaledVec = true) : F32VecBridge n eBase rawBits scaledVec`
- `theorem f32MatBridge_sound (m n : Nat) (eBase : Int) (rawBits : List (List UInt32)) (scaledMat : List (List Int)) (h : f32MatBridgeCheck m n eBase rawBits scaledMat = true) : F32MatBridge m n eBase rawBits scaledMat`

## `LlmSafety` (`WorldFold/LlmSafety.lean`)

### Public `Prop` Specifications
- `def CausalMaskSpec (seqLen : Nat) (mask : List (List Int)) : Prop`
- `def LoraMergeEquiv (m n r : Nat) (W B A Wmerged : List (List Int)) (alpha : Int) : Prop`
- `def QuantErrorBound (n : Nat) (orig dequant : List Int) (maxErr : Nat) : Prop`

### Public Soundness Theorems
- `theorem causal_mask_sound (seqLen : Nat) (mask : List (List Int)) (h : causalMaskCheck seqLen mask = true) : CausalMaskSpec seqLen mask`
- `theorem lora_merge_sound (m n r : Nat) (W B A Wmerged : List (List Int)) (alpha : Int) (h : loraMergeCheck m n r W B A Wmerged alpha = true) : LoraMergeEquiv m n r W B A Wmerged alpha`
- `theorem quant_error_bound_sound (n : Nat) (orig dequant : List Int) (maxErr : Nat) (h : quantErrorCheck n orig dequant maxErr = true) : QuantErrorBound n orig dequant maxErr`

## `LpDual` (`WorldFold/LpDual.lean`)

### Public `Prop` Specifications
- `def LpFeasible (n mIneq mEq : Nat) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub : List Int) (x : Nat → Int) : Prop`
- `def LpLowerBound (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub : List Int) (dualVal : Int) : Prop`
- `def LpGlobalOpt (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub xStar : List Int) : Prop`
- `def LpInfeasible (n mIneq mEq : Nat) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub : List Int) : Prop`
- `def LpFeasibleRat (n mIneq mEq : Nat) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub : List Int) (D : Int) (u : Nat → Int) : Prop`
- `def LpLowerBoundRat (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub : List Int) (dualVal : Int) : Prop`
- `def LpGlobalOptRat (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub xStar : List Int) : Prop`
- `def LpInfeasibleRat (n mIneq mEq : Nat) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub : List Int) : Prop`

### Public Soundness Theorems
- `theorem lpPrimalCheck_sound (n mIneq mEq : Nat) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub xStar : List Int) (h : lpPrimalCheck n mIneq mEq aIneq bIneq aEq bEq lb ub xStar = true) : LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub (vecGet xStar)`
- `theorem lpDualCheck_sound (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub yIneq yEq zLo zHi : List Int) (h : lpDualCheck n mIneq mEq c aIneq aEq yIneq yEq zLo zHi = true) : LpLowerBound n mIneq mEq c aIneq bIneq aEq bEq lb ub (lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi)`
- `theorem lpDualCheck_sound_rat (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub yIneq yEq zLo zHi : List Int) (h : lpDualCheck n mIneq mEq c aIneq aEq yIneq yEq zLo zHi = true) : LpLowerBoundRat n mIneq mEq c aIneq bIneq aEq bEq lb ub (lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi)`
- `theorem lpOptCheck_sound_rat (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub xStar yIneq yEq zLo zHi : List Int) (h : lpOptCheck n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar yIneq yEq zLo zHi = true) : LpGlobalOptRat n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar`
- `theorem lpInfeasibleCheck_sound_rat (n mIneq mEq : Nat) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub yIneq yEq zLo zHi : List Int) (h : lpInfeasibleCheck n mIneq mEq aIneq bIneq aEq bEq lb ub yIneq yEq zLo zHi = true) : LpInfeasibleRat n mIneq mEq aIneq bIneq aEq bEq lb ub`
- `theorem lpOptCheck_sound (n mIneq mEq : Nat) (c : List Int) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub xStar yIneq yEq zLo zHi : List Int) (h : lpOptCheck n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar yIneq yEq zLo zHi = true) : LpGlobalOpt n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar`
- `theorem lpInfeasibleCheck_sound (n mIneq mEq : Nat) (aIneq : List (List Int)) (bIneq : List Int) (aEq : List (List Int)) (bEq : List Int) (lb ub yIneq yEq zLo zHi : List Int) (h : lpInfeasibleCheck n mIneq mEq aIneq bIneq aEq bEq lb ub yIneq yEq zLo zHi = true) : LpInfeasible n mIneq mEq aIneq bIneq aEq bEq lb ub`

## `NetworkGraph` (`WorldFold/NetworkGraph.lean`)

### Public `Prop` Specifications
- `def IsValidWalk (edges : List WEdge) : Nat → Nat → List WEdge → Prop`
- `def IsShortestPotential (edges : List WEdge) (pi : Nat → Int) : Prop`
- `def ShortestPathOptimal (edges : List WEdge) (s t : Nat) (wStar : List WEdge) : Prop`
- `def LongestPathOptimal (edges : List WEdge) (s t : Nat) (wStar : List WEdge) : Prop`
- `def ValidFlow (n : Nat) (cap : List (List Int)) (s t : Nat) (f : Nat → Nat → Int) : Prop`
- `def ValidCut (s t : Nat) (inS : Nat → Bool) : Prop`
- `def MaxFlowMinCutOptimal (n : Nat) (cap : List (List Int)) (s t : Nat) (fStar : List (List Int)) (inSStar : List Bool) : Prop`
- `def FeasibleSupplyFlow (n : Nat) (cap : List (List Int)) (supply : List Int) (f : Nat → Nat → Int) : Prop`
- `def MinCostFlowOptimal (n : Nat) (cap cost : List (List Int)) (supply : List Int) (fStar : List (List Int)) : Prop`

### Public Soundness Theorems
- `theorem validWalkCheck_sound (edges : List WEdge) : ∀ (s t : Nat) (walk : List WEdge), validWalkCheck edges s t walk = true → IsValidWalk edges s t walk`
- `theorem shortestPath_sound (edges : List WEdge) (s t : Nat) (wStar : List WEdge) (dist : List Int) (h : shortestPathCheck edges s t wStar dist = true) : ShortestPathOptimal edges s t wStar`
- `theorem negCycle_refutes_potential (edges : List WEdge) (v0 : Nat) (cyc : List WEdge) (h : negCycleCheck edges v0 cyc = true) : ¬ ∃ pi : Nat → Int, IsShortestPotential edges pi`
- `theorem longestPath_sound (edges : List WEdge) (s t : Nat) (wStar : List WEdge) (earliest : List Int) (h : longestPathCheck edges s t wStar earliest = true) : LongestPathOptimal edges s t wStar`
- `theorem maxFlow_le_minCut (n : Nat) (cap : List (List Int)) (s t : Nat) (hs : s < n) (f : Nat → Nat → Int) (hf : ValidFlow n cap s t f) (inS : Nat → Bool) (hcut : ValidCut s t inS) : flowValue n s f ≤ cutCap n cap inS`
- `theorem maxFlowMinCut_sound (n : Nat) (cap : List (List Int)) (s t : Nat) (fStar : List (List Int)) (inSStar : List Bool) (h : maxFlowMinCutCheck n cap s t fStar inSStar = true) : MaxFlowMinCutOptimal n cap s t fStar inSStar`
- `theorem minCostFlow_sound (n : Nat) (cap cost : List (List Int)) (supply : List Int) (fStar : List (List Int)) (pi : List Int) (z : List (List Int)) (h : minCostFlowCheck n cap cost supply fStar pi z = true) : MinCostFlowOptimal n cap cost supply fStar`

## `OrderMono` (`WorldFold/OrderMono.lean`)

### Public `Prop` Specifications
- `def IsNonDecreasing (n : Nat) (xs : List Int) : Prop`

### Public Soundness Theorems
- `theorem isNonDecreasing_sound (n : Nat) (xs : List Int) (h : isNonDecreasingCheck n xs = true) : IsNonDecreasing n xs`
- `theorem isNonDecreasingCheck_iff (n : Nat) (xs : List Int) : isNonDecreasingCheck n xs = true ↔ xs.length = n ∧ IsNonDecreasing n xs`

## `QpKkt` (`WorldFold/QpKkt.lean`)

### Public `Prop` Specifications
- `def QpKktSpec (n mEq mIneq : Nat) (Q : List (List Int)) (c lower upper w : List Int) (aEq : List (List Int)) (bEq yEq : List Int) (aIneq : List (List Int)) (bIneq yIneq : List Int) (scale : Int) (pTol1e pTol2e dTol2e cTol3e : Nat) : Prop`
- `def QpExactGlobalOpt (n mEq mIneq : Nat) (Q L : List (List Int)) (c lower upper w : List Int) (aEq : List (List Int)) (bEq : List Int) (aIneq : List (List Int)) (bIneq : List Int) : Prop`

### Public Soundness Theorems
- `theorem qp_kkt_sound (n mEq mIneq : Nat) (Q : List (List Int)) (c lower upper w : List Int) (aEq : List (List Int)) (bEq yEq : List Int) (aIneq : List (List Int)) (bIneq yIneq : List Int) (scale : Int) (pTol1e pTol2e dTol2e cTol3e : Nat) (h : qpKktCheck n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq scale pTol1e pTol2e dTol2e cTol3e = true) : QpKktSpec n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq scale pTol1e pTol2e dTol2e cTol3e`
- `theorem quadObj2_sub_expansion (n : Nat) (L : List (List Int)) (c w : List Int) (w' : Nat → Int) : quadObj2 n L c w' - quadObj2 n L c (vecGet w) = quadFormLLT n L (fun i => w' i - vecGet w i) + 2 * rangeSum n (fun i => (rangeSum n (fun j => lltEntry n L i j * vecGet w j) + vecGet c i) * (w' i - vecGet w i))`
- `theorem qp_exact_global_opt (n mEq mIneq : Nat) (Q L : List (List Int)) (c lower upper w : List Int) (aEq : List (List Int)) (bEq yEq : List Int) (aIneq : List (List Int)) (bIneq yIneq : List Int) (hQ : ∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j) (hkkt : QpKktSpec n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq 1 0 0 0 0) (w' : Nat → Int) (hBox' : ∀ i, i < n → vecGet lower i ≤ w' i ∧ w' i ≤ vecGet upper i) (hEq' : ∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * w' j) = vecGet bEq k) (hIneq' : ∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * w' j) ≤ vecGet bIneq k) : quadObj2 n L c (vecGet w) ≤ quadObj2 n L c w'`
- `theorem qp_exact_global_opt_sound (n mEq mIneq : Nat) (Q L : List (List Int)) (c lower upper w : List Int) (aEq : List (List Int)) (bEq yEq : List Int) (aIneq : List (List Int)) (bIneq yIneq : List Int) (h : qpExactGlobalOptCheck n mEq mIneq Q L c lower upper w aEq bEq yEq aIneq bIneq yIneq = true) : QpExactGlobalOpt n mEq mIneq Q L c lower upper w aEq bEq aIneq bIneq`
- `theorem qp_approx_subopt_bound (n mEq mIneq : Nat) (Q L : List (List Int)) (c lower upper w : List Int) (aEq : List (List Int)) (bEq yEq : List Int) (aIneq : List (List Int)) (bIneq yIneq : List Int) (pTol2 dTol2 cTol3 boxDiam yBound : Nat) (hQ : ∀ i j, i < n → j < n → matGet Q i j = lltEntry n L i j) (hkkt : QpKktSpec n mEq mIneq Q c lower upper w aEq bEq yEq aIneq bIneq yIneq 1 0 pTol2 dTol2 cTol3) (hyBound : ∀ k, k < mEq → -(yBound : Int) ≤ vecGet yEq k ∧ vecGet yEq k ≤ (yBound : Int)) (w' : Nat → Int) (hBox' : ∀ i, i < n → vecGet lower i ≤ w' i ∧ w' i ≤ vecGet upper i) (hDiam : ∀ i, i < n → -(boxDiam : Int) ≤ w' i - vecGet w i ∧ w' i - vecGet w i ≤ (boxDiam : Int)) (hEq' : ∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * w' j) = vecGet bEq k) (hIneq' : ∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * w' j) ≤ vecGet bIneq k) : quadObj2 n L c (vecGet w) - quadObj2 n L c w' ≤ 2 * ((n : Int) * ((dTol2 : Int) * (boxDiam : Int)) + (mEq : Int) * ((yBound : Int) * (pTol2 : Int)) + (mIneq : Int) * (cTol3 : Int))`
- `theorem qp_approx_subopt_sound (n mEq mIneq : Nat) (Q L : List (List Int)) (c lower upper w : List Int) (aEq : List (List Int)) (bEq yEq : List Int) (aIneq : List (List Int)) (bIneq yIneq : List Int) (pTol2 dTol2 cTol3 boxDiam yBound : Nat) (h : qpApproxSuboptCheck n mEq mIneq Q L c lower upper w aEq bEq yEq aIneq bIneq yIneq pTol2 dTol2 cTol3 yBound = true) : ∀ w' : Nat → Int, (∀ i, i < n → vecGet lower i ≤ w' i ∧ w' i ≤ vecGet upper i) → (∀ i, i < n → -(boxDiam : Int) ≤ w' i - vecGet w i ∧ w' i - vecGet w i ≤ (boxDiam : Int)) → (∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * w' j) = vecGet bEq k) → (∀ k, k < mIneq → rangeSum n (fun j => matGet aIneq k j * w' j) ≤ vecGet bIneq k) → quadObj2 n L c (vecGet w) - quadObj2 n L c w' ≤ 2 * ((n : Int) * ((dTol2 : Int) * (boxDiam : Int)) + (mEq : Int) * ((yBound : Int) * (pTol2 : Int)) + (mIneq : Int) * (cTol3 : Int))`

## `RegKalman` (`WorldFold/RegKalman.lean`)

### Public `Prop` Specifications
- `def OlsGlobalOpt (m n : Nat) (X : List (List Int)) (y βHat : List Int) : Prop`
- `def OlsGlobalOptRat (m n : Nat) (X : List (List Int)) (y βHat : List Int) : Prop`
- `def RidgeUniqueOpt (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int) : Prop`
- `def RidgeUniqueOptRat (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int) : Prop`
- `def IsPsdMat (n : Nat) (Pnew : List (List Int)) : Prop`
- `def KalmanJosephFullSpec (n m : Nat) (scale : Int) (H P R A Lp K Lr Pnew : List (List Int)) : Prop`

### Public Soundness Theorems
- `theorem ols_normal_eq_sound (m n : Nat) (X : List (List Int)) (y βHat : List Int) (h : olsNormalEqCheck m n X y βHat = true) : OlsGlobalOpt m n X y βHat`
- `theorem ols_normal_eq_sound_rat (m n : Nat) (X : List (List Int)) (y βHat : List Int) (h : olsNormalEqCheck m n X y βHat = true) : OlsGlobalOptRat m n X y βHat`
- `theorem ridge_normal_eq_sound (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int) (h : ridgeNormalEqCheck m n X y lam wHat = true) : RidgeUniqueOpt m n X y lam wHat`
- `theorem ridge_normal_eq_sound_rat (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int) (h : ridgeNormalEqCheck m n X y lam wHat = true) : RidgeUniqueOptRat m n X y lam wHat`
- `theorem kalman_joseph_psd_sound (n m : Nat) (A Lp K Lr Pnew : List (List Int)) (h : kalmanJosephCheck n m A Lp K Lr Pnew = true) : IsPsdMat n Pnew`
- `theorem kalman_joseph_full_sound (n m : Nat) (scale : Int) (H P R A Lp K Lr Pnew : List (List Int)) (h : kalmanJosephFullCheck n m scale H P R A Lp K Lr Pnew = true) : KalmanJosephFullSpec n m scale H P R A Lp K Lr Pnew`

## `Spline` (`WorldFold/Spline.lean`)

### Public `Prop` Specifications
- `def NaturalCubicSplineSpec (k : Nat) (h y a b c d : List Int) : Prop`

### Public Soundness Theorems
- `theorem natural_cubic_spline_sound (k : Nat) (h y a b c d : List Int) (hchk : naturalCubicSplineCheck k h y a b c d = true) : NaturalCubicSplineSpec k h y a b c d`

## `StatsRisk` (`WorldFold/StatsRisk.lean`)

### Public `Prop` Specifications
- `def BhFdrSpec (m : Nat) (scale : Int) (pSorted qSorted : List Int) : Prop`
- `def IsCvarFeasible (T n : Nat) (R : List (List Int)) (budget : Int) (w : Nat → Int) (η : Int) (u : Nat → Int) : Prop`
- `def MinCvarLowerBound (T n : Nat) (R : List (List Int)) (denom budget gamma : Int) : Prop`
- `def MinCvarLowerBoundScaled (T n : Nat) (R : List (List Int)) (denom lamScale budget gamma : Int) : Prop`

### Public Soundness Theorems
- `theorem bh_fdr_sound (m : Nat) (scale : Int) (pSorted qSorted : List Int) (h : bhFdrCheck m scale pSorted qSorted = true) : BhFdrSpec m scale pSorted qSorted`
- `theorem min_cvar_dual_scaled_sound (T n : Nat) (R : List (List Int)) (denom lamScale budget gamma : Int) (lam : List Int) (h : minCvarDualScaledCheck T n R denom lamScale gamma lam = true) : MinCvarLowerBoundScaled T n R denom lamScale budget gamma`
- `theorem min_cvar_dual_sound (T n : Nat) (R : List (List Int)) (denom budget gamma : Int) (lam : List Int) (h : minCvarDualCheck T n R denom gamma lam = true) : MinCvarLowerBound T n R denom budget gamma`

## `Wasserstein` (`WorldFold/Wasserstein.lean`)

### Public `Prop` Specifications
- `def IsOneLipschitz (φ : Int → Int) : Prop`
- `def Wasserstein1dOptimal (n : Nat) (u v : List Int) : Prop`

### Public Soundness Theorems
- `theorem wasserstein1d_kr_dual (n : Nat) (u v : List Int) (φ : Int → Int) (hlip : IsOneLipschitz φ) : rangeSum n (fun i => φ (vecGet u i)) - rangeSum n (fun i => φ (vecGet v i)) ≤ transportCost n u v id`
- `theorem wasserstein1d_comonotone_optimal : ∀ (n : Nat) (u v : List Int), IsNonDecreasing n u → IsNonDecreasing n v → ∀ σ : Nat → Nat, IsValidMatching n n σ → transportCost n u v id ≤ transportCost n u v σ`
- `theorem wasserstein1d_sound (n : Nat) (u v : List Int) (h : wasserstein1dCheck n u v = true) : Wasserstein1dOptimal n u v`
