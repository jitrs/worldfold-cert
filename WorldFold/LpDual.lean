import WorldFold.Basic

/-!
  `WorldFold.LpDual` — Soundness theorems for General Linear Programming:
  - Weak duality lower bound over all box/equality/inequality-feasible vectors `x : Nat → Int`
    (note: `LpLowerBound` holds vacuously if the feasible set is empty),
  - Zero-duality-gap global optimality (`LpGlobalOpt` / `LpGlobalOptRat`) when primal objective
    equals dual objective (note: candidate `xStar : List Int` lies on the integer lattice while
    competitors `u / D ∈ ℚⁿ` are arbitrary rationals; fractional optima require pre-scaling),
  - Generalized LP Farkas infeasibility refutation (`LpInfeasible` / `LpInfeasibleRat`).
-/

namespace WorldFold.LpDual

/-- Linear objective `cᵀ x = ∑_{j=0}^{n-1} c[j] * x j`. -/
def lpObj (n : Nat) (c : List Int) (x : Nat → Int) : Int :=
  rangeSum n (fun j => vecGet c j * x j)

/-- General LP feasibility over box bounds `lb ≤ x ≤ ub`,
    linear inequalities `A_ineq x ≤ b_ineq`, and linear equalities `A_eq x = b_eq`. -/
def LpFeasible (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub : List Int) (x : Nat → Int) : Prop :=
  (∀ j, j < n → vecGet lb j ≤ x j ∧ x j ≤ vecGet ub j) ∧
  (∀ i, i < mIneq → rangeSum n (fun j => matGet aIneq i j * x j) ≤ vecGet bIneq i) ∧
  (∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * x j) = vecGet bEq k)

/-- Dual objective value for multipliers `(yIneq, yEq, zLo, zHi)`. -/
def lpDualObj (n mIneq mEq : Nat)
    (bIneq bEq lb ub yIneq yEq zLo zHi : List Int) : Int :=
  - rangeSum mIneq (fun i => vecGet yIneq i * vecGet bIneq i)
  - rangeSum mEq (fun k => vecGet yEq k * vecGet bEq k)
  + rangeSum n (fun j => vecGet zLo j * vecGet lb j)
  - rangeSum n (fun j => vecGet zHi j * vecGet ub j)

/-- Weak duality proposition: `dualVal` is a certified lower bound on `cᵀ x` for ALL feasible `x`. -/
def LpLowerBound (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub : List Int) (dualVal : Int) : Prop :=
  ∀ x : Nat → Int,
    LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub x →
    dualVal ≤ lpObj n c x

/-- Zero-duality-gap global optimality proposition: `xStar` is feasible and minimizes `cᵀ x`
    over ALL feasible `x`. -/
def LpGlobalOpt (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub xStar : List Int) : Prop :=
  LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub (vecGet xStar) ∧
  ∀ x : Nat → Int,
    LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub x →
    lpObj n c (vecGet xStar) ≤ lpObj n c x

/-- Generalized LP infeasibility proposition: no feasible vector `x` exists. -/
def LpInfeasible (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub : List Int) : Prop :=
  ¬ ∃ x : Nat → Int, LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub x

private def lpDualObjFast (n mIneq mEq : Nat)
    (bIneq bEq lb ub yIneq yEq zLo zHi : List Int) : Int :=
  - dotPrefix mIneq yIneq bIneq
  - dotPrefix mEq yEq bEq
  + dotPrefix n zLo lb
  - dotPrefix n zHi ub

private theorem lpDualObjFast_eq_lpDualObj (n mIneq mEq : Nat)
    (bIneq bEq lb ub yIneq yEq zLo zHi : List Int) :
    lpDualObjFast n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi =
      lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi := by
  unfold lpDualObjFast lpDualObj
  rw [dotPrefix_eq_rangeSum, dotPrefix_eq_rangeSum, dotPrefix_eq_rangeSum, dotPrefix_eq_rangeSum]

/-- Executable checker for primal feasibility of `xStar` with exact input shape checks
    and row-wise `dotPrefix` (rejects silent zero-padding). -/
def lpPrimalCheck (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub xStar : List Int) : Bool :=
  matShapeCheck aIneq mIneq n &&
  vecShapeCheck bIneq mIneq &&
  matShapeCheck aEq mEq n &&
  vecShapeCheck bEq mEq &&
  vecShapeCheck lb n &&
  vecShapeCheck ub n &&
  vecShapeCheck xStar n &&
  rangeAll n (fun j =>
    decide (vecGet lb j ≤ vecGet xStar j) && decide (vecGet xStar j ≤ vecGet ub j)) &&
  rangeAll mIneq (fun i =>
    decide (dotPrefix n (aIneq.getD i []) xStar ≤ vecGet bIneq i)) &&
  rangeAll mEq (fun k =>
    decide (dotPrefix n (aEq.getD k []) xStar = vecGet bEq k))

/-- Executable checker for dual feasibility & stationarity with exact input shape checks
    at the checker boundary (`Prop`s interpret out-of-range indices via `vecGet`).
    Note: `bIneq`, `bEq`, `lb`, `ub` are not inputs to `lpDualCheck` (they are length-checked
    by `lpOptCheck` and `lpInfeasibleCheck`; standalone callers of `lpDualCheck_sound` should
    guard their lengths with `vecShapeCheck`).
    Checks `yIneq ≥ 0`, `zLo ≥ 0`, `zHi ≥ 0`, and
    `c[j] + ∑_i yIneq[i]*A_ineq[i,j] + ∑_k yEq[k]*A_eq[k,j] - zLo[j] + zHi[j] = 0`. -/
def lpDualCheck (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (aEq : List (List Int))
    (yIneq yEq zLo zHi : List Int) : Bool :=
  vecShapeCheck c n &&
  matShapeCheck aIneq mIneq n &&
  matShapeCheck aEq mEq n &&
  vecShapeCheck yIneq mIneq &&
  vecShapeCheck yEq mEq &&
  vecShapeCheck zLo n &&
  vecShapeCheck zHi n &&
  rangeAll mIneq (fun i => decide (0 ≤ vecGet yIneq i)) &&
  rangeAll n (fun j => decide (0 ≤ vecGet zLo j) && decide (0 ≤ vecGet zHi j)) &&
  rangeAll n (fun j =>
    decide (
      vecGet c j
      + rangeSum mIneq (fun i => vecGet yIneq i * matGet aIneq i j)
      + rangeSum mEq (fun k => vecGet yEq k * matGet aEq k j)
      - vecGet zLo j + vecGet zHi j = 0))

/-- Executable checker for exact LP global optimality (primal feasible + dual feasible + zero duality gap). -/
def lpOptCheck (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub xStar yIneq yEq zLo zHi : List Int) : Bool :=
  lpPrimalCheck n mIneq mEq aIneq bIneq aEq bEq lb ub xStar &&
  lpDualCheck n mIneq mEq c aIneq aEq yIneq yEq zLo zHi &&
  decide (dotPrefix n c xStar = lpDualObjFast n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi)

/-- Executable checker for generalized LP infeasibility (`c = 0` dual witness with strictly positive
    dual objective and exact input shape checks). -/
def lpInfeasibleCheck (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub yIneq yEq zLo zHi : List Int) : Bool :=
  vecShapeCheck bIneq mIneq &&
  vecShapeCheck bEq mEq &&
  vecShapeCheck lb n &&
  vecShapeCheck ub n &&
  lpDualCheck n mIneq mEq (List.replicate n 0) aIneq aEq yIneq yEq zLo zHi &&
  decide (0 < lpDualObjFast n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi)

theorem lpPrimalCheck_sound (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub xStar : List Int)
    (h : lpPrimalCheck n mIneq mEq aIneq bIneq aEq bEq lb ub xStar = true) :
    LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub (vecGet xStar) := by
  unfold lpPrimalCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have h1 := rangeAll_sound n _ h.1.1.2 j hj
    rw [Bool.and_eq_true] at h1
    exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩
  · intro i hi
    have h1 := of_decide_eq_true (rangeAll_sound mIneq _ h.1.2 i hi)
    rw [dotPrefix_eq_rangeSum] at h1
    exact h1
  · intro k hk
    have h1 := of_decide_eq_true (rangeAll_sound mEq _ h.2 k hk)
    rw [dotPrefix_eq_rangeSum] at h1
    exact h1

theorem lpDualCheck_sound (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub yIneq yEq zLo zHi : List Int)
    (h : lpDualCheck n mIneq mEq c aIneq aEq yIneq yEq zLo zHi = true) :
    LpLowerBound n mIneq mEq c aIneq bIneq aEq bEq lb ub
      (lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi) := by
  unfold lpDualCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at h
  have hyIneq : ∀ i, i < mIneq → 0 ≤ vecGet yIneq i := fun i hi =>
    of_decide_eq_true (rangeAll_sound mIneq _ h.1.1.2 i hi)
  have hzLo : ∀ j, j < n → 0 ≤ vecGet zLo j := fun j hj => by
    have hz := rangeAll_sound n _ h.1.2 j hj
    rw [Bool.and_eq_true] at hz
    exact of_decide_eq_true hz.1
  have hzHi : ∀ j, j < n → 0 ≤ vecGet zHi j := fun j hj => by
    have hz := rangeAll_sound n _ h.1.2 j hj
    rw [Bool.and_eq_true] at hz
    exact of_decide_eq_true hz.2
  have hstat : ∀ j, j < n →
      vecGet c j
      + rangeSum mIneq (fun i => vecGet yIneq i * matGet aIneq i j)
      + rangeSum mEq (fun k => vecGet yEq k * matGet aEq k j)
      - vecGet zLo j + vecGet zHi j = 0 := fun j hj =>
    of_decide_eq_true (rangeAll_sound n _ h.2 j hj)
  intro x ⟨hbox, hineq, heq⟩
  -- Rewrite c[j] * x j using dual stationarity
  have hobj_eq : lpObj n c x =
      - rangeSum n (fun j => rangeSum mIneq (fun i => vecGet yIneq i * matGet aIneq i j) * x j)
      - rangeSum n (fun j => rangeSum mEq (fun k => vecGet yEq k * matGet aEq k j) * x j)
      + rangeSum n (fun j => vecGet zLo j * x j)
      - rangeSum n (fun j => vecGet zHi j * x j) := by
    unfold lpObj
    have hpt : ∀ j, j < n →
        vecGet c j * x j =
          (0 - rangeSum mIneq (fun i => vecGet yIneq i * matGet aIneq i j) * x j
             - rangeSum mEq (fun k => vecGet yEq k * matGet aEq k j) * x j
             + vecGet zLo j * x j
             - vecGet zHi j * x j) := by
      intro j hj
      have hs := hstat j hj
      have hc : vecGet c j =
          -(rangeSum mIneq (fun i => vecGet yIneq i * matGet aIneq i j))
          - rangeSum mEq (fun k => vecGet yEq k * matGet aEq k j)
          + vecGet zLo j - vecGet zHi j := by omega
      rw [hc]
      simp only [Int.sub_mul, Int.add_mul, Int.neg_mul]
      omega
    rw [rangeSum_congr n _ _ hpt]
    simp only [rangeSum_sub, rangeSum_add, rangeSum_zero n (fun _ => 0) (fun _ _ => rfl)]
    omega
  -- Swap double sums for A_ineq and A_eq
  have hswapIneq :
      rangeSum n (fun j => rangeSum mIneq (fun i => vecGet yIneq i * matGet aIneq i j) * x j) =
      rangeSum mIneq (fun i => vecGet yIneq i * rangeSum n (fun j => matGet aIneq i j * x j)) := by
    have h1 : rangeSum n (fun j => rangeSum mIneq (fun i => vecGet yIneq i * matGet aIneq i j) * x j) =
              rangeSum n (fun j => rangeSum mIneq (fun i => vecGet yIneq i * (matGet aIneq i j * x j))) := by
      apply rangeSum_congr; intro j _
      rw [← rangeSum_mul_right]
      apply rangeSum_congr; intro i _
      exact Int.mul_assoc _ _ _
    rw [h1, rangeSum_swap]
    apply rangeSum_congr; intro i _
    rw [← rangeSum_mul_left]
  have hswapEq :
      rangeSum n (fun j => rangeSum mEq (fun k => vecGet yEq k * matGet aEq k j) * x j) =
      rangeSum mEq (fun k => vecGet yEq k * rangeSum n (fun j => matGet aEq k j * x j)) := by
    have h1 : rangeSum n (fun j => rangeSum mEq (fun k => vecGet yEq k * matGet aEq k j) * x j) =
              rangeSum n (fun j => rangeSum mEq (fun k => vecGet yEq k * (matGet aEq k j * x j))) := by
      apply rangeSum_congr; intro j _
      rw [← rangeSum_mul_right]
      apply rangeSum_congr; intro k _
      exact Int.mul_assoc _ _ _
    rw [h1, rangeSum_swap]
    apply rangeSum_congr; intro k _
    rw [← rangeSum_mul_left]
  -- Bound each of the four terms
  have htermIneq :
      rangeSum mIneq (fun i => vecGet yIneq i * rangeSum n (fun j => matGet aIneq i j * x j)) ≤
      rangeSum mIneq (fun i => vecGet yIneq i * vecGet bIneq i) := by
    apply rangeSum_le_rangeSum; intro i hi
    exact Int.mul_le_mul_of_nonneg_left (hineq i hi) (hyIneq i hi)
  have htermEq :
      rangeSum mEq (fun k => vecGet yEq k * rangeSum n (fun j => matGet aEq k j * x j)) =
      rangeSum mEq (fun k => vecGet yEq k * vecGet bEq k) := by
    apply rangeSum_congr; intro k hk
    rw [heq k hk]
  have htermLo :
      rangeSum n (fun j => vecGet zLo j * vecGet lb j) ≤
      rangeSum n (fun j => vecGet zLo j * x j) := by
    apply rangeSum_le_rangeSum; intro j hj
    exact Int.mul_le_mul_of_nonneg_left (hbox j hj).1 (hzLo j hj)
  have htermHi :
      rangeSum n (fun j => vecGet zHi j * x j) ≤
      rangeSum n (fun j => vecGet zHi j * vecGet ub j) := by
    apply rangeSum_le_rangeSum; intro j hj
    exact Int.mul_le_mul_of_nonneg_left (hbox j hj).2 (hzHi j hj)
  unfold lpDualObj
  rw [hobj_eq, hswapIneq, hswapEq, htermEq]
  omega

private theorem lpObj_replicate_zero (n : Nat) (x : Nat → Int) :
    lpObj n (List.replicate n 0) x = 0 := by
  unfold lpObj
  apply rangeSum_zero
  intro j hj
  unfold vecGet
  simp [List.getD_eq_getElem?_getD, hj]

/-! ### Rational-Domain (`ℚⁿ`) Soundness via Homogeneous Denominator `D > 0` (Zero Mathlib) -/

/-- General LP feasibility over rational vectors `x = u / D ∈ ℚⁿ` (`0 < D`). -/
def LpFeasibleRat (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub : List Int) (D : Int) (u : Nat → Int) : Prop :=
  0 < D ∧
  (∀ j, j < n → D * vecGet lb j ≤ u j ∧ u j ≤ D * vecGet ub j) ∧
  (∀ i, i < mIneq → rangeSum n (fun j => matGet aIneq i j * u j) ≤ D * vecGet bIneq i) ∧
  (∀ k, k < mEq → rangeSum n (fun j => matGet aEq k j * u j) = D * vecGet bEq k)

/-- Rational weak duality: `D * dualVal ≤ cᵀ u` for ALL rational feasible `u / D ∈ ℚⁿ`. -/
def LpLowerBoundRat (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub : List Int) (dualVal : Int) : Prop :=
  ∀ (D : Int) (u : Nat → Int),
    LpFeasibleRat n mIneq mEq aIneq bIneq aEq bEq lb ub D u →
    D * dualVal ≤ lpObj n c u

/-- Rational zero-duality-gap global optimality over ALL rational feasible `u / D ∈ ℚⁿ`
    (candidate `xStar : List Int` lies on the integer lattice; fractional optima require pre-scaling). -/
def LpGlobalOptRat (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub xStar : List Int) : Prop :=
  LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub (vecGet xStar) ∧
  ∀ (D : Int) (u : Nat → Int),
    LpFeasibleRat n mIneq mEq aIneq bIneq aEq bEq lb ub D u →
    D * lpObj n c (vecGet xStar) ≤ lpObj n c u

/-- Rational LP infeasibility: NO rational feasible vector `u / D ∈ ℚⁿ` exists. -/
def LpInfeasibleRat (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub : List Int) : Prop :=
  ¬ ∃ (D : Int) (u : Nat → Int),
    LpFeasibleRat n mIneq mEq aIneq bIneq aEq bEq lb ub D u

theorem lpDualCheck_sound_rat (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub yIneq yEq zLo zHi : List Int)
    (h : lpDualCheck n mIneq mEq c aIneq aEq yIneq yEq zLo zHi = true) :
    LpLowerBoundRat n mIneq mEq c aIneq bIneq aEq bEq lb ub
      (lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi) := by
  intro D u ⟨_, hbox, hineq, heq⟩
  have hscaled :
      LpFeasible n mIneq mEq
        aIneq (bIneq.map (fun b => D * b))
        aEq (bEq.map (fun b => D * b))
        (lb.map (fun l => D * l)) (ub.map (fun b => D * b)) u := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj; rw [vecGet_map_mul, vecGet_map_mul]; exact hbox j hj
    · intro i hi; rw [vecGet_map_mul]; exact hineq i hi
    · intro k hk; rw [vecGet_map_mul]; exact heq k hk
  have hle := lpDualCheck_sound n mIneq mEq c
    aIneq (bIneq.map (fun b => D * b))
    aEq (bEq.map (fun b => D * b))
    (lb.map (fun l => D * l)) (ub.map (fun b => D * b))
    yIneq yEq zLo zHi h u hscaled
  have hdual_eq :
      lpDualObj n mIneq mEq
        (bIneq.map (fun b => D * b)) (bEq.map (fun b => D * b))
        (lb.map (fun l => D * l)) (ub.map (fun b => D * b))
        yIneq yEq zLo zHi =
      D * lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi := by
    have hterm : ∀ (m : Nat) (a b : List Int),
        rangeSum m (fun i => vecGet a i * vecGet (b.map (fun v => D * v)) i) =
        D * rangeSum m (fun i => vecGet a i * vecGet b i) := by
      intro m a b
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro i _
      rw [vecGet_map_mul, Int.mul_left_comm]
    unfold lpDualObj
    rw [hterm mIneq yIneq bIneq, hterm mEq yEq bEq, hterm n zLo lb, hterm n zHi ub]
    simp only [Int.mul_sub, Int.mul_add, Int.mul_neg]
  rw [hdual_eq] at hle
  exact hle

theorem lpOptCheck_sound_rat (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub xStar yIneq yEq zLo zHi : List Int)
    (h : lpOptCheck n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar yIneq yEq zLo zHi = true) :
    LpGlobalOptRat n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar := by
  unfold lpOptCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hprim := lpPrimalCheck_sound n mIneq mEq aIneq bIneq aEq bEq lb ub xStar h.1.1
  have hdual := lpDualCheck_sound_rat n mIneq mEq c aIneq bIneq aEq bEq lb ub yIneq yEq zLo zHi h.1.2
  have hgap : lpObj n c (vecGet xStar) = lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi := by
    have hg := of_decide_eq_true h.2
    rw [dotPrefix_eq_rangeSum, lpDualObjFast_eq_lpDualObj] at hg
    exact hg
  refine ⟨hprim, fun D u hu => ?_⟩
  rw [hgap]
  exact hdual D u hu

theorem lpInfeasibleCheck_sound_rat (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub yIneq yEq zLo zHi : List Int)
    (h : lpInfeasibleCheck n mIneq mEq aIneq bIneq aEq bEq lb ub yIneq yEq zLo zHi = true) :
    LpInfeasibleRat n mIneq mEq aIneq bIneq aEq bEq lb ub := by
  unfold lpInfeasibleCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hdual := lpDualCheck_sound_rat n mIneq mEq (List.replicate n 0) aIneq bIneq aEq bEq lb ub yIneq yEq zLo zHi h.1.2
  have hpos : 0 < lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi := by
    have hp := of_decide_eq_true h.2
    rw [lpDualObjFast_eq_lpDualObj] at hp
    exact hp
  intro ⟨D, u, hu⟩
  have hle := hdual D u hu
  have hDpos : 0 < D := hu.1
  have hprod : 0 < D * lpDualObj n mIneq mEq bIneq bEq lb ub yIneq yEq zLo zHi :=
    Int.mul_pos hDpos hpos
  rw [lpObj_replicate_zero] at hle
  omega

private theorem lpFeasible_toRat (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub : List Int) (x : Nat → Int)
    (hx : LpFeasible n mIneq mEq aIneq bIneq aEq bEq lb ub x) :
    LpFeasibleRat n mIneq mEq aIneq bIneq aEq bEq lb ub 1 x := by
  rcases hx with ⟨hbox, hineq, heq⟩
  refine ⟨by omega, fun j hj => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · simpa [Int.one_mul] using hbox j hj
  · simpa [Int.one_mul] using hineq i hi
  · simpa [Int.one_mul] using heq k hk

theorem lpOptCheck_sound (n mIneq mEq : Nat)
    (c : List Int)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub xStar yIneq yEq zLo zHi : List Int)
    (h : lpOptCheck n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar yIneq yEq zLo zHi = true) :
    LpGlobalOpt n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar := by
  rcases lpOptCheck_sound_rat n mIneq mEq c aIneq bIneq aEq bEq lb ub xStar yIneq yEq zLo zHi h with
    ⟨hprim, hrat⟩
  refine ⟨hprim, fun x hx => ?_⟩
  have h1 := hrat 1 x (lpFeasible_toRat n mIneq mEq aIneq bIneq aEq bEq lb ub x hx)
  simpa [Int.one_mul] using h1

theorem lpInfeasibleCheck_sound (n mIneq mEq : Nat)
    (aIneq : List (List Int)) (bIneq : List Int)
    (aEq : List (List Int)) (bEq : List Int)
    (lb ub yIneq yEq zLo zHi : List Int)
    (h : lpInfeasibleCheck n mIneq mEq aIneq bIneq aEq bEq lb ub yIneq yEq zLo zHi = true) :
    LpInfeasible n mIneq mEq aIneq bIneq aEq bEq lb ub := by
  have hrat := lpInfeasibleCheck_sound_rat n mIneq mEq aIneq bIneq aEq bEq lb ub yIneq yEq zLo zHi h
  intro ⟨x, hx⟩
  exact hrat ⟨1, x, lpFeasible_toRat n mIneq mEq aIneq bIneq aEq bEq lb ub x hx⟩

end WorldFold.LpDual
