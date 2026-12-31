import WorldFold

/-!
  `Examples.EdgeCasesAndBoundaries` — Official Lean 4.33.0 boundary, edge-case,
  and anti-vacuity test suite for all core kernels.
-/

set_option autoImplicit false

namespace Examples.EdgeCasesAndBoundaries

open WorldFold
open WorldFold.OrderMono
open WorldFold.Farkas
open WorldFold.LpDual
open WorldFold.Assignment
open WorldFold.NetworkGraph
open WorldFold.GraphCausal
open WorldFold.RegKalman
open WorldFold.StatsRisk
open WorldFold.Spline
open WorldFold.Ieee754
open WorldFold.Compose

/-! ### 1. `OrderMono` (`n = 0`, `n = 1`, nontrivial, and unsorted rejection) -/

theorem order_mono_empty : IsNonDecreasing 0 [] :=
  isNonDecreasing_sound 0 [] rfl

theorem order_mono_singleton : IsNonDecreasing 1 [-42] :=
  isNonDecreasing_sound 1 [-42] rfl

theorem order_mono_nontrivial : IsNonDecreasing 4 [-5, 0, 0, 9] :=
  isNonDecreasing_sound 4 [-5, 0, 0, 9] rfl

theorem order_mono_rejects_unsorted : isNonDecreasingCheck 3 [1, 3, 2] = false := rfl

theorem order_mono_rejects_short_padding : isNonDecreasingCheck 3 [-1] = false := rfl

theorem bit_exact_rejects_empty_padding :
    WorldFold.BitExact.intervalsDisjointCheck 3 [] [] 0 = false := rfl

theorem pava_rejects_short_y_padding :
    WorldFold.ConformalPava.pavaKktCheck 1 [1] [] [0] = false := rfl

theorem pava_rejects_short_w_padding :
    WorldFold.ConformalPava.pavaKktCheck 1 [] [123] [0] = false := rfl

/-! ### 2. `RegKalman.OlsGlobalOpt` (`ols_normal_eq_sound`) -/

-- X = [[1, 0], [0, 1], [1, 1]], y = [1, 2, 3] => XᵀX = [[2,1],[1,2]], Xᵀy = [4,5], w* = [1, 2]
theorem ols_global_opt_example :
    OlsGlobalOpt 3 2 [[1, 0], [0, 1], [1, 1]] [1, 2, 3] [1, 2] :=
  ols_normal_eq_sound 3 2 [[1, 0], [0, 1], [1, 1]] [1, 2, 3] [1, 2] rfl

/-! ### 3. `Farkas` with `mEq > 0` equality branch -/

-- Equality x0 - x1 = 0, inequality x0 + x1 <= 0; lam=[1], mu=[0] => v=[1,1] > 0;
-- With mu=[1]: H_ineq=[[2, 0]], H_eq=[[-1, 1]], lam=[1], mu=[1] => v=[1, 1] > 0!
theorem farkas_with_equality_branch :
    FarkasInfeasible 2 1 1 [[2, 0]] [[-1, 1]] :=
  farkas_infeasible_sound 2 1 1 [[2, 0]] [[-1, 1]] [1] [1] rfl

/-! ### 4. `LpDual`: All 4 duals strictly active + `LpLowerBound` (weak duality gap) + `lpPrimalCheck_sound` -/

-- min x0 + x1 + 2 x2 s.t. x0 + x1 <= 2, x1 + x2 = 3, lb=[1,0,0], ub=[4,4,2]
-- x* = [1, 1, 2] (obj=6); yIneq=[2], yEq=[-3], zLo=[3,0,0], zHi=[0,0,1] (dualObj = -4+9+3-2 = 6)
theorem lp_all_four_duals_active :
    LpGlobalOpt 3 1 1
      [1, 1, 2] [[1, 1, 0]] [2] [[0, 1, 1]] [3] [1, 0, 0] [4, 4, 2] [1, 1, 2] :=
  lpOptCheck_sound 3 1 1
    [1, 1, 2] [[1, 1, 0]] [2] [[0, 1, 1]] [3] [1, 0, 0] [4, 4, 2] [1, 1, 2]
    [2] [-3] [3, 0, 0] [0, 0, 1] rfl

theorem lp_primal_feasible_example :
    LpFeasible 3 1 1
      [[1, 1, 0]] [2] [[0, 1, 1]] [3] [1, 0, 0] [4, 4, 2] (vecGet [1, 1, 2]) :=
  lpPrimalCheck_sound 3 1 1
    [[1, 1, 0]] [2] [[0, 1, 1]] [3] [1, 0, 0] [4, 4, 2] [1, 1, 2] rfl

-- Weak duality lower bound with strictly positive duality gap (dualObj = 1 < opt = 6):
theorem lp_weak_dual_lower_bound_example :
    LpLowerBound 3 1 1
      [1, 1, 2] [[1, 1, 0]] [2] [[0, 1, 1]] [3] [1, 0, 0] [4, 4, 2] 1 :=
  lpDualCheck_sound 3 1 1
    [1, 1, 2] [[1, 1, 0]] [2] [[0, 1, 1]] [3] [1, 0, 0] [4, 4, 2]
    [0] [0] [1, 1, 2] [0, 0, 0] rfl

theorem lp_weak_dual_is_not_strong_opt :
    lpOptCheck 3 1 1
      [1, 1, 2] [[1, 1, 0]] [2] [[0, 1, 1]] [3] [1, 0, 0] [4, 4, 2] [1, 1, 2]
      [0] [0] [1, 1, 2] [0, 0, 0] = false := rfl

/-! ### 5. `Assignment`: Square (`v > 0`), Nontrivial Rectangular (`v < 0`), & 3 Guard Rejections -/

-- Square 2x2 with strictly positive column duals v = [2, 3]:
theorem assignment_square_pos_v :
    AssignmentOptimal 2 2 [[2, 5], [4, 3]] [0, 1] :=
  assignment_dual_sound 2 2 [[2, 5], [4, 3]] [0, 1] [0, 0] [2, 3] rfl

-- Nontrivial rectangular 2x3 with strictly negative matched column duals v = [-4, -3, 0]:
theorem assignment_rect_nontrivial_v :
    AssignmentOptimal 2 3 [[1, 10, 5], [10, 2, 5]] [0, 1] :=
  assignment_dual_sound 2 3 [[1, 10, 5], [10, 2, 5]] [0, 1] [5, 5] [-4, -3, 0] rfl

-- Guard rejection 1: Rectangular with positive v[j] > 0 MUST be rejected
theorem assignment_rect_rejects_pos_v :
    assignmentDualCheck 2 3 [[2, 5, 1], [4, 1, 3]] [2, 1] [0, 0] [0, 1, 1] = false := rfl

-- Guard rejection 2: Rectangular with nonzero unmatched column dual v[2] = -1 MUST be rejected
theorem assignment_rect_rejects_unmatched_neg_v :
    assignmentDualCheck 2 3 [[1, 10, 5], [10, 2, 5]] [0, 1] [5, 5] [-4, -3, -1] = false := rfl

-- Guard rejection 3: nRows > nCols MUST be rejected
theorem assignment_rejects_more_rows_than_cols :
    assignmentDualCheck 3 2 [[1, 2], [3, 4], [5, 6]] [0, 1, 0] [0, 0, 0] [0, 0] = false := rfl

/-! ### 6. `NetworkGraph`: Empty Walk `s=t`, Negative Edges (No Cycle), Zero Flow, Nontrivial Cut -/

def negEdgeGraph : List WEdge := [(0, 1, 4), (0, 2, 5), (2, 1, -3)]

theorem shortest_path_empty_walk :
    ShortestPathOptimal negEdgeGraph 0 0 [] :=
  shortestPath_sound negEdgeGraph 0 0 [] [0, 2, 5] rfl

theorem shortest_path_negative_edges :
    ShortestPathOptimal negEdgeGraph 0 1 [(0, 2, 5), (2, 1, -3)] :=
  shortestPath_sound negEdgeGraph 0 1 [(0, 2, 5), (2, 1, -3)] [0, 2, 5] rfl

-- Disconnected zero-flow max-flow / min-cut boundary
def discCap : List (List Int) :=
  [[0, 5, 0], [0, 0, 0], [0, 0, 0]]
def zeroFlow : List (List Int) :=
  [[0, 0, 0], [0, 0, 0], [0, 0, 0]]

theorem max_flow_zero_disconnected :
    MaxFlowMinCutOptimal 3 discCap 0 2 zeroFlow [true, true, false] :=
  maxFlowMinCut_sound 3 discCap 0 2 zeroFlow [true, true, false] rfl

-- Nontrivial internal cut S = {0, 1}, flow != cap (edge 0->1 has cap 10, flow 3)
def ntCap : List (List Int) :=
  [[0, 10, 0], [0, 0, 3], [0, 0, 0]]
def ntFlow : List (List Int) :=
  [[0, 3, 0], [0, 0, 3], [0, 0, 0]]

theorem max_flow_nontrivial_internal_cut :
    MaxFlowMinCutOptimal 3 ntCap 0 2 ntFlow [true, true, false] :=
  maxFlowMinCut_sound 3 ntCap 0 2 ntFlow [true, true, false] rfl

-- Anti-vacuity: empty cycle and disconnected walk rejected
theorem neg_cycle_rejects_empty : negCycleCheck negEdgeGraph 0 [] = false := rfl
theorem walk_rejects_disconnected : validWalkCheck [(0, 1, 1)] 0 2 [(0, 1, 1)] = false := rfl

/-! ### 7. `GraphCausal`: `dag_acyclic_sound`, Collider `dsep_separated_sound`, `active_trail_sound`, `minimal_backdoor_sound` -/

-- Collider graph: 0 -> 2 <- 1, 2 -> 3
def colAdj : List (List Bool) :=
  [[false, false, true, false],
   [false, false, true, false],
   [false, false, false, true],
   [false, false, false, false]]

theorem dag_acyclic_collider : IsDag 4 colAdj :=
  dag_acyclic_sound 4 colAdj [0, 1, 2, 3] [0, 1, 2, 3] rfl

-- Given cond = ∅, 0 and 1 are d-separated (collider 2 blocks!)
theorem dsep_collider_blocked :
    DSeparated 4 colAdj 0 1 [false, false, false, false] :=
  dsep_separated_sound 4 colAdj
    [false, false, false, false] [false, false, false, false]
    [false, false, false, false] [false, false, true, true] 0 1 rfl

-- Anti-vacuity: conditioning on collider 2 breaks d-separation check
theorem dsep_collider_opened_rejected :
    dSepSeparatedCheck 4 colAdj
      [false, false, true, false] [false, false, true, false]
      [false, false, false, false] [false, false, true, true] 0 1 = false := rfl

-- Conditioning on descendant 3 opens collider 2 -> explicit active trail 0 -> 2 <- 1 proves ¬DSeparated!
theorem active_trail_descendant_opens_collider :
    ¬ DSeparated 4 colAdj 0 1 [false, false, false, true] :=
  active_trail_sound 4 colAdj [false, false, false, true] 0 1 2
    [0, 2, 1] [false, false, true] [0, 1] [[], [2, 3]] rfl

-- 2-confounder DAG: Z0=0 -> X=2, Z0=0 -> Y=3; Z1=1 -> X=2, Z1=1 -> Y=3; X=2 -> Y=3
def twoConfAdj : List (List Bool) :=
  [[false, false, true, true],
   [false, false, true, true],
   [false, false, false, true],
   [false, false, false, false]]

def twoConfMut : List (List Bool) :=
  [[false, false, true, true],
   [false, false, true, true],
   [false, false, false, false],
   [false, false, false, false]]

theorem minimal_backdoor_two_confounders :
    MinimalBackdoor 4 twoConfAdj twoConfMut 2 3 [true, true, false, false] :=
  minimal_backdoor_sound 4 twoConfAdj twoConfMut [0, 1, 2, 3] [0, 1, 2, 3] 2 3
    [false, false, true, false] [true, true, false, false] [false, false, true, true]
    [true, true, false, false] [true, true, false, false] [false, false, false, false]
    [2, 2, 0, 0]
    [[2, 0, 3], [2, 1, 3], [], []]
    [[false, true, false], [false, true, false], [], []]
    [[0, 0], [0, 0], [], []]
    [[[], []], [[], []], [], []] rfl

/-! ### 8. `Spline`: Single-segment `k=1` + 7 Individual Single-Point Breakages -/

theorem spline_single_segment :
    NaturalCubicSplineSpec 1 [2] [1, 5] [1] [2] [0] [0] :=
  natural_cubic_spline_sound 1 [2] [1, 5] [1] [2] [0] [0] rfl

-- Base 2-segment valid spline: h=[1,1], y=[0,2,8], a=[0,2], b=[1,4], c=[0,3], d=[1,-1]
theorem spline_rejects_k0 : naturalCubicSplineCheck 0 [] [0] [] [] [] [] = false := rfl
theorem spline_rejects_h0 : naturalCubicSplineCheck 1 [0] [1, 1] [1] [0] [0] [0] = false := rfl
theorem spline_rejects_c0_only :
    naturalCubicSplineCheck 2 [1, 1] [0, 3, 8] [0, 2] [1, 4] [0, 3] [1, -1] = false := rfl
theorem spline_rejects_c1_only :
    naturalCubicSplineCheck 2 [1, 1] [0, 2, 9] [0, 2] [1, 5] [0, 3] [1, -1] = false := rfl
theorem spline_rejects_c2_only :
    naturalCubicSplineCheck 2 [1, 1] [0, 2, 8] [0, 2] [1, 4] [0, 2] [1, 0] = false := rfl
theorem spline_rejects_left_nat_only :
    naturalCubicSplineCheck 1 [1] [0, 2] [0] [1] [1] [0] = false := rfl
theorem spline_rejects_right_nat_only :
    naturalCubicSplineCheck 1 [1] [0, 2] [0] [1] [0] [1] = false := rfl

/-! ### 9. `StatsRisk`: BH-FDR `q = scale` Cap Branch -/

-- p = [40, 80], scale = 100: raw 2*40/1 = 80, raw 2*80/2 = 80; take p=[60, 90] => raw 120 capped to 100, raw 90 -> mon = [90, 90]
-- Take p = [90, 95], scale = 100: rank 2 -> 2*95/2 = 95; rank 1 -> 2*90/1 = 180 -> capped to 95;
-- Take p = [60, 100], scale = 100: rank 2 -> 100; rank 1 -> min(100, 120) = 100 (exercises q = scale cap!)
theorem bh_fdr_scale_cap_branch :
    BhFdrSpec 2 100 [60, 100] [100, 100] :=
  bh_fdr_sound 2 100 [60, 100] [100, 100] rfl

/-! ### 10. `Ieee754`: `-0.0`, Subnormals, `k = 64` Pass vs `k = 65` Reject, `diff = -1`, `f32` Edge Cases -/

-- Negative zero (-0.0 = 0x8000000000000000) aligns to 0 at any eBase
theorem ieee754_f64_neg_zero :
    F64Aligned (-52) 0x8000000000000000 0 :=
  f64Aligned_sound (-52) 0x8000000000000000 0 rfl

theorem ieee754_f64_neg_zero_rejects_nonzero :
    f64AlignedCheck (-52) 0x8000000000000000 1 = false := rfl

-- Smallest positive f64 subnormal: 0x0000000000000001 (mant = 1, exp2 = -1074)
theorem ieee754_f64_min_subnormal :
    F64Aligned (-1074) 0x0000000000000001 1 :=
  f64Aligned_sound (-1074) 0x0000000000000001 1 rfl

-- Exact shift boundary k = 64 PASSES: eBase = -1138, exp2 = -1074 => k = 64, 1 * 2^64 = 18446744073709551616
theorem ieee754_f64_shift_64_boundary_pass :
    F64Aligned (-1138) 0x0000000000000001 18446744073709551616 :=
  f64Aligned_sound (-1138) 0x0000000000000001 18446744073709551616 rfl

-- Exact shift boundary k = 65 REJECTS
theorem ieee754_f64_shift_65_boundary_reject :
    f64AlignedCheck (-1139) 0x0000000000000001 36893488147419103232 = false := rfl

-- Negative shift (diff = -1) REJECTS
theorem ieee754_f64_neg_shift_reject :
    f64AlignedCheck (-1073) 0x0000000000000001 0 = false := rfl

-- F64VecBridge direct example (mixing normal 1.0, -0.0, and 2.0)
theorem ieee754_f64_vec_bridge_example :
    F64VecBridge 3 (-52)
      [0x3FF0000000000000, 0x8000000000000000, 0x4000000000000000]
      [4503599627370496, 0, 9007199254740992] :=
  f64VecBridge_sound 3 (-52)
    [0x3FF0000000000000, 0x8000000000000000, 0x4000000000000000]
    [4503599627370496, 0, 9007199254740992] rfl

-- f32 edge cases: -0.0, min subnormal (0x00000001, exp2=-149), NaN, +Inf, -Inf
theorem ieee754_f32_neg_zero : F32Aligned (-24) 0x80000000 0 :=
  f32Aligned_sound (-24) 0x80000000 0 rfl

theorem ieee754_f32_min_subnormal : F32Aligned (-149) 0x00000001 1 :=
  f32Aligned_sound (-149) 0x00000001 1 rfl

theorem ieee754_f32_rejects_nan : f32AlignedCheck (-24) 0x7FC00000 0 = false := rfl
theorem ieee754_f32_rejects_pos_inf : f32AlignedCheck (-24) 0x7F800000 0 = false := rfl
theorem ieee754_f32_rejects_neg_inf : f32AlignedCheck (-24) 0xFF800000 0 = false := rfl

-- Additional IEEE-754 boundary regressions: f64 -Inf, sNaN, max subnormal, min normal, max finite,
-- neg subnormal, decodeF64?/decodeF32?, and f32 shift k=64 pass vs k=65 reject.
theorem ieee754_f64_rejects_neg_inf : f64AlignedCheck (-52) 0xFFF0000000000000 0 = false := rfl
theorem ieee754_f64_rejects_snan : f64AlignedCheck (-52) 0x7FF0000000000001 0 = false := rfl
theorem ieee754_f64_max_subnormal :
    F64Aligned (-1074) 0x000FFFFFFFFFFFFF 4503599627370495 :=
  f64Aligned_sound (-1074) 0x000FFFFFFFFFFFFF 4503599627370495 rfl
theorem ieee754_f64_min_normal :
    F64Aligned (-1074) 0x0010000000000000 4503599627370496 :=
  f64Aligned_sound (-1074) 0x0010000000000000 4503599627370496 rfl
theorem ieee754_f64_max_finite :
    F64Aligned 971 0x7FEFFFFFFFFFFFFF 9007199254740991 :=
  f64Aligned_sound 971 0x7FEFFFFFFFFFFFFF 9007199254740991 rfl
theorem ieee754_f64_neg_subnormal :
    F64Aligned (-1074) 0x8000000000000001 (-1) :=
  f64Aligned_sound (-1074) 0x8000000000000001 (-1) rfl
theorem ieee754_decodeF64_opt_nan : decodeF64? 0x7FF8000000000000 = none := rfl
theorem ieee754_decodeF64_opt_one : decodeF64? 0x3FF0000000000000 = some (4503599627370496, -52) := rfl
theorem ieee754_decodeF32_opt_inf : decodeF32? 0x7F800000 = none := rfl
theorem ieee754_f32_shift_64_pass :
    F32Aligned (-213) 0x00000001 18446744073709551616 :=
  f32Aligned_sound (-213) 0x00000001 18446744073709551616 rfl
theorem ieee754_f32_shift_65_reject :
    f32AlignedCheck (-214) 0x00000001 36893488147419103232 = false := rfl

/-! ### 11. `Compose`: `chain_certs3_dep`, `error_budget_add`, `vec_error_budget_add` -/

theorem compose_chain_certs3_example :
    ChainedCert3Dep
      (fun w : List Int => IsNonDecreasing 2 w)
      (fun w z : List Int =>
        OlsGlobalOpt 3 2 [[1, 0], [0, 1], [1, 1]] [1, 2, 3] w ∧
        z = [vecGet w 0 - 1])
      (fun z : List Int => F64Aligned (-52) 0x8000000000000000 (vecGet z 0))
      ([1, 2] : List Int) ([1, 2] : List Int)
      ([0] : List Int) ([0] : List Int) :=
  chain_certs3_dep
    (isNonDecreasing_sound 2 [1, 2] rfl)
    rfl
    ⟨ols_global_opt_example, rfl⟩
    rfl
    ieee754_f64_neg_zero

theorem compose_error_budget_add_example :
    AbsErrLe 105 100 7 :=
  error_budget_add (a := 105) (b := 103) (c := 100) (eps1 := 2) (eps2 := 5)
    (by unfold AbsErrLe; omega)
    (by unfold AbsErrLe; omega)

theorem compose_vec_error_budget_add_example :
    VecInfErrLe 2 [105, -18] [100, -20] 7 :=
  vec_error_budget_add (n := 2) (u := [105, -18]) (v := [103, -19]) (w := [100, -20])
    (eps1 := 2) (eps2 := 5)
    ⟨rfl, rfl, fun i hi => by
      have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl <;> (unfold AbsErrLe vecGet; simp)⟩
    ⟨rfl, rfl, fun i hi => by
      have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl <;> (unfold AbsErrLe vecGet; simp)⟩

/-! ### 12. Optimization & LinAlg: Shape-Lock Rejections, `KalmanJosephFull`, `RidgeUniqueOptRat`, `qp_approx_subopt_sound` -/

theorem farkas_rejects_short_col :
    farkasInfeasibleCheck 2 1 0 [[1]] [] [1] [] = false := rfl

-- Counterfactual shape-lock rejections (every case below WOULD have passed under zero-padding without shape checks):
theorem cholesky_rejects_short_mat :
    WorldFold.Cholesky.choleskySpdCheck 2 [[1, 0]] [[1, 0], [0, 1]] 1 1 = false := rfl

theorem ldl_rejects_extra_D :
    WorldFold.Cholesky.ldlExactPdCheck 2 [[1, 0], [0, 1]] [[1, 0], [0, 1]] [1, 1, 99] 1 = false := rfl

theorem lp_primal_rejects_short_ub :
    lpPrimalCheck 2 0 0 [] [] [] [] [0, 0] [1] [0, 0] = false := rfl

theorem lp_infeasible_rejects_short_ub :
    lpInfeasibleCheck 2 0 1 [] [] [[1, 1]] [20] [0, 0] [6] [] [-1] [0, 0] [1, 1] = false := rfl

theorem qp_kkt_rejects_short_w :
    WorldFold.QpKkt.qpKktCheck 2 0 0 [[1, 0], [0, 1]] [0, 0] [0, 0] [1, 1] [0]
      [] [] [] [] [] [] 1 0 0 0 0 = false := rfl

theorem ols_rejects_short_y :
    olsNormalEqCheck 2 1 [[1], [0]] [1] [1] = false := rfl

theorem ridge_rejects_short_w :
    ridgeNormalEqCheck 2 2 [[1, 0], [0, 1]] [2, 0] 1 [1] = false := rfl

theorem kalman_rejects_short_mat :
    kalmanJosephCheck 1 1 [[0]] [[1]] [[0]] [[1]] [] = false := rfl

theorem spline_rejects_empty_y_padding :
    naturalCubicSplineCheck 1 [1] [] [] [] [] [] = false := rfl

-- Full Kalman Joseph update: n=1, m=1, scale=2, H=[[1]], P=[[4]], R=[[4]], K=[[1]], A=2-1=[[1]],
-- Lp=[[2]], Lr=[[2]], Pnew = (1*2)^2 + (1*2)^2 = [[8]]
theorem kalman_joseph_full_example :
    KalmanJosephFullSpec 1 1 2 [[1]] [[4]] [[4]] [[1]] [[2]] [[1]] [[2]] [[8]] :=
  kalman_joseph_full_sound 1 1 2 [[1]] [[4]] [[4]] [[1]] [[2]] [[1]] [[2]] [[8]] rfl

-- Anti-vacuity: broken A = [[0]] when K = [[0]], scale = 1 MUST be rejected by kalmanJosephFullCheck!
theorem kalman_joseph_full_rejects_bad_A :
    kalmanJosephFullCheck 1 1 1 [[1]] [[1]] [[1]] [[0]] [[1]] [[0]] [[1]] [[0]] = false := rfl

-- Anti-vacuity: wrong Pnew = [[9]] (true Joseph update is [[8]]) MUST be rejected!
theorem kalman_joseph_full_rejects_bad_Pnew :
    kalmanJosephFullCheck 1 1 2 [[1]] [[4]] [[4]] [[1]] [[2]] [[1]] [[2]] [[9]] = false := rfl

-- Ridge rational-domain strict unique optimality: X = I₂, y = [2, 4], lam = 1 => (I + I) w = [2, 4] => wHat = [1, 2]
theorem ridge_unique_opt_rat_example :
    RidgeUniqueOptRat 2 2 [[1, 0], [0, 1]] [2, 4] 1 [1, 2] :=
  ridge_normal_eq_sound_rat 2 2 [[1, 0], [0, 1]] [2, 4] 1 [1, 2] rfl

-- Atomic executable approximate QP suboptimality bound (Q=I₂, c=[-2,-4], box=[0,10], w=[2,3], dTol2=1)
theorem qp_approx_subopt_sound_example :
    ∀ w' : Nat → Int,
      (∀ i, i < 2 → vecGet [0, 0] i ≤ w' i ∧ w' i ≤ vecGet [10, 10] i) →
      (∀ i, i < 2 → -(10 : Int) ≤ w' i - vecGet [2, 3] i ∧ w' i - vecGet [2, 3] i ≤ (10 : Int)) →
      (∀ k, k < 0 → rangeSum 2 (fun j => matGet [] k j * w' j) = vecGet [] k) →
      (∀ k, k < 0 → rangeSum 2 (fun j => matGet [] k j * w' j) ≤ vecGet [] k) →
      WorldFold.QpKkt.quadObj2 2 [[1, 0], [0, 1]] [-2, -4] (vecGet [2, 3]) -
        WorldFold.QpKkt.quadObj2 2 [[1, 0], [0, 1]] [-2, -4] w' ≤
        2 * ((2 : Int) * ((1 : Int) * (10 : Int)) + (0 : Int) * ((0 : Int) * (0 : Int)) + (0 : Int) * (0 : Int)) :=
  WorldFold.QpKkt.qp_approx_subopt_sound 2 0 0
    [[1, 0], [0, 1]] [[1, 0], [0, 1]] [-2, -4] [0, 0] [10, 10] [2, 3]
    [] [] [] [] [] [] 0 1 0 10 0 rfl

#print axioms kalman_joseph_full_example
#print axioms ridge_unique_opt_rat_example
#print axioms qp_approx_subopt_sound_example

/-! ### 13. Graph, Flow & Causal: Counterfactual Shape Locks, `dSep` `x,y ∉ cond`, `sidZeroSubgraph` -/

theorem max_flow_rejects_short_cap :
    maxFlowMinCutCheck 2 [] 0 1 [] [true] = false := rfl

theorem min_cost_flow_rejects_short_supply :
    minCostFlowCheck 2 [[0, 0], [0, 0]] [[0, 0], [0, 0]] [] [[0, 0], [0, 0]] [0, 0] [[0, 0], [0, 0]] = false := rfl

theorem shortest_path_rejects_oob_dist :
    shortestPathCheck [(0, 1, 0)] 0 1 [(0, 1, 0)] [0] = false := rfl

theorem assignment_rejects_empty_match :
    assignmentDualCheck 1 1 [] [] [] [] = false := rfl

theorem dag_rejects_truncated_adj :
    dagAcyclicCheck 2 [] [0, 1] [0, 1] = false := rfl

theorem dsep_rejects_y_in_cond :
    dSepSeparatedCheck 2 [[false, false], [false, false]]
      [false, true] [false, true] [false, false] [false, false] 0 1 = false := rfl

theorem sid_zero_subgraph_example :
    SidZero 4 colAdj colAdj :=
  sid_zero_subgraph_sound 4 colAdj colAdj [0, 1, 2, 3] [0, 1, 2, 3] rfl

theorem sid_zero_subgraph_rejects_missing_edge :
    sidZeroSubgraphCheck 2 [[false, true], [false, false]] [[false, false], [false, false]]
      [0, 1] [0, 1] = false := rfl

#print axioms sid_zero_subgraph_example

/-! ### 14. Stats, AI & PIT: Counterfactual Shape-Lock Rejections -/

theorem pit_rejects_short_event_time :
    WorldFold.CausalPit.pitBarrierCheck 1 1 [] [] [] [0] 0 = false := rfl

theorem purged_split_rejects_short_timestamps :
    WorldFold.CausalPit.purgedSplitCheck 2 1 1 [-1] [0] [1] 0 = false := rfl

theorem causal_mask_rejects_empty_mat :
    WorldFold.LlmSafety.causalMaskCheck 4 [] = false := rfl

theorem lora_merge_rejects_empty_mats :
    WorldFold.LlmSafety.loraMergeCheck 2 2 1 [] [] [] [] 1 = false := rfl

theorem quant_error_rejects_empty_vecs :
    WorldFold.LlmSafety.quantErrorCheck 4 [] [] 0 = false := rfl

theorem min_cvar_rejects_empty_R :
    minCvarDualCheck 1 1 [] 1 0 [1] = false := rfl

theorem conformal_rejects_short_weights :
    WorldFold.ConformalPava.conformalCoverageCheck 2 [0, 100] [1] 0 1 10 = false := rfl

/-! ### 15. Conservation (Multi-Period Double-Entry Ledger) & Dual-Clock Causal Propagation -/

/-- 2-account, 2-period ledger with internal transfers and external flows:
    t=0: bal=[100, 50], ext=[10, 0], posting (0 -> 1, 30) => bal=[80, 80] (total 150 -> 160)
    t=1: bal=[80, 80], ext=[0, -20], posting (1 -> 0, 15) => bal=[95, 45] (total 160 -> 140). -/
theorem ledger_conserved_example :
    WorldFold.Conservation.LedgerConserved 2 2
      [[100, 50], [80, 80], [95, 45]]
      [[10, 0], [0, -20]]
      [[(0, 1, 30)], [(1, 0, 15)]] :=
  WorldFold.Conservation.ledger_conserved_sound 2 2
    [[100, 50], [80, 80], [95, 45]]
    [[10, 0], [0, -20]]
    [[(0, 1, 30)], [(1, 0, 15)]] rfl

/-- Closed-system invariant corollary: zero external flow preserves total balance across all periods. -/
theorem ledger_closed_invariant_example :
    ∀ t, t ≤ 2 →
      WorldFold.Conservation.totalBalance 2 [[100, 50], [70, 80], [85, 65]] t =
        WorldFold.Conservation.totalBalance 2 [[100, 50], [70, 80], [85, 65]] 0 :=
  WorldFold.Conservation.ledger_closed_invariant 2 2
    [[100, 50], [70, 80], [85, 65]]
    [[0, 0], [0, 0]]
    [[(0, 1, 30)], [(1, 0, 15)]]
    (WorldFold.Conservation.ledger_conserved_sound 2 2
      [[100, 50], [70, 80], [85, 65]]
      [[0, 0], [0, 0]]
      [[(0, 1, 30)], [(1, 0, 15)]] rfl)
    (fun t i ht hi => by
      match t, i with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
      | t + 2, _ => omega
      | _, i + 2 => omega)

theorem ledger_rejects_imbalance :
    WorldFold.Conservation.ledgerConservedCheck 2 1
      [[100, 50], [80, 81]] [[10, 0]] [[(0, 1, 30)]] = false := rfl

theorem ledger_rejects_oob_posting :
    WorldFold.Conservation.ledgerConservedCheck 2 1
      [[100, 50], [70, 50]] [[0, 0]] [[(0, 2, 30)]] = false := rfl

theorem ledger_rejects_short_balances :
    WorldFold.Conservation.ledgerConservedCheck 2 1
      [[0, 0]] [[0, 0]] [[]] = false := rfl

theorem ledger_rejects_short_ext_flow :
    WorldFold.Conservation.ledgerConservedCheck 2 1
      [[0, 0], [0, 0]] [] [[]] = false := rfl

theorem ledger_rejects_short_postings :
    WorldFold.Conservation.ledgerConservedCheck 2 1
      [[0, 0], [0, 0]] [[0, 0]] [] = false := rfl

/-- Boundary case `T = 0` (single initial snapshot, zero periods). -/
theorem ledger_empty_period_boundary :
    WorldFold.Conservation.LedgerConserved 2 0 [[100, 50]] [] [] :=
  WorldFold.Conservation.ledger_conserved_sound 2 0 [[100, 50]] [] [] rfl

/-- 3-node dual-clock causal propagation with both a synchronous `delay = 0` edge (0 -> 1)
    and a positive-delay edge (1 -> 2, d = 5). -/
theorem causal_propagation_example :
    WorldFold.CausalPit.CausalPropagationSpec 3 [10, 12, 20] [8, 10, 18]
      [(0, 1, 0), (1, 2, 5)] :=
  WorldFold.CausalPit.causal_propagation_sound 3 [10, 12, 20] [8, 10, 18] [0, 1, 2]
    [(0, 1, 0), (1, 2, 5)] rfl

theorem causal_prop_rejects_inversion :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 15] [8, 14] [0, 1]
      [(0, 1, 5)] = false := rfl

theorem causal_prop_rejects_zero_delay_cycle :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 10] [10, 10] [0, 1]
      [(0, 1, 0), (1, 0, 0)] = false := rfl

/-- Equal-rank zero-delay cycle: verifies the strict `<` rank requirement for zero-delay edges. -/
theorem causal_prop_rejects_equal_rank_zero_delay_cycle :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 10] [10, 10] [0, 0]
      [(0, 1, 0), (1, 0, 0)] = false := rfl

theorem causal_prop_rejects_local_clock_violation :
    WorldFold.CausalPit.causalPropagationCheck 2 [5, 10] [6, 10] [0, 1]
      [(0, 1, 0)] = false := rfl

theorem causal_prop_rejects_negative_delay :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 10] [10, 10] [0, 1]
      [(0, 1, -1)] = false := rfl

theorem causal_prop_rejects_oob_endpoint :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 12] [8, 10] [0, 1]
      [(0, 2, 0)] = false := rfl

/-- Source OOB `(2, 1, 0)`: `vecGet sendTime 2 = 0 ≤ 10` and `natGet rank 2 = 0 < 1`,
    so only the `u < n` guard rejects it. -/
theorem causal_prop_rejects_oob_source :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 12] [8, 10] [0, 1]
      [(2, 1, 0)] = false := rfl

theorem causal_prop_rejects_short_send_time :
    WorldFold.CausalPit.causalPropagationCheck 2 [10] [8, 10] [0, 1]
      [] = false := rfl

theorem causal_prop_rejects_short_recv_time :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 12] [8] [0, 1]
      [] = false := rfl

theorem causal_prop_rejects_short_rank :
    WorldFold.CausalPit.causalPropagationCheck 2 [10, 12] [8, 10] [0]
      [(0, 1, 0)] = false := rfl

/-- Rectangular `n = 2, m = 1` full Kalman Joseph update (verifies column transposition `Hᵀ`, `Lpᵀ`, `Lrᵀ`). -/
theorem kalman_joseph_full_rect_example :
    WorldFold.RegKalman.KalmanJosephFullSpec 2 1 2
      [[1, 0]] [[1, 0], [0, 1]] [[1]] [[1, 0], [-1, 2]]
      [[1, 0], [0, 1]] [[1], [1]] [[1]] [[2, 0], [0, 6]] :=
  WorldFold.RegKalman.kalman_joseph_full_sound 2 1 2
    [[1, 0]] [[1, 0], [0, 1]] [[1]] [[1, 0], [-1, 2]]
    [[1, 0], [0, 1]] [[1], [1]] [[1]] [[2, 0], [0, 6]] rfl

/-- Rectangular `m = 2, n = 3, r = 2` LoRA merge (verifies transposed `Aᵀ` + `dotPrefix`). -/
theorem lora_merge_rect_example :
    WorldFold.LlmSafety.LoraMergeEquiv 2 3 2
      [[1, 2, 3], [4, 5, 6]] [[1, 0], [2, 1]] [[1, 2, 0], [0, 1, 3]]
      [[3, 6, 3], [8, 15, 12]] 2 :=
  WorldFold.LlmSafety.lora_merge_sound 2 3 2
    [[1, 2, 3], [4, 5, 6]] [[1, 0], [2, 1]] [[1, 2, 0], [0, 1, 3]]
    [[3, 6, 3], [8, 15, 12]] 2 rfl

/-! ### 16. Public Corollary, Equivalence (`iff`), and IEEE-754 Spec Completion -/

theorem farkas_infeasible_rat_example :
    ∀ (D : Int) (u : Nat → Int), 0 < D →
      (∀ j, j < 2 → 0 < u j) →
      (∀ k, k < 1 → rangeSum 2 (fun j => matGet [[2, 0]] k j * u j) ≤ 0) →
      (∀ k, k < 1 → rangeSum 2 (fun j => matGet [[-1, 1]] k j * u j) = 0) →
      False :=
  farkas_infeasible_rat 2 1 1 [[2, 0]] [[-1, 1]] farkas_with_equality_branch

theorem cholesky_exact_A_symm_example :
    ∀ i j, i < 2 → j < 2 → matGet [[4, 2], [2, 5]] i j = matGet [[4, 2], [2, 5]] j i :=
  WorldFold.Cholesky.cholesky_exact_A_symm 2 [[4, 2], [2, 5]] [[2, 0], [1, 2]] 1
    (WorldFold.Cholesky.cholesky_spd_sound 2 [[4, 2], [2, 5]] [[2, 0], [1, 2]] 1 0 rfl)

theorem ldl_exact_A_symm_example :
    ∀ i j, i < 2 → j < 2 → matGet [[4, 4], [4, 8]] i j = matGet [[4, 4], [4, 8]] j i :=
  WorldFold.Cholesky.ldl_exact_A_symm 2 [[4, 4], [4, 8]] [[1, 0], [1, 1]] [4, 4] 1
    (WorldFold.Cholesky.ldl_exact_pd_sound 2 [[4, 4], [4, 8]] [[1, 0], [1, 1]] [4, 4] 1 rfl)

theorem sid_zero_implies_subgraph_example :
    IsDirectedSubgraph 4 colAdj colAdj :=
  ((sidZero_iff_directedSubgraph 4 colAdj colAdj).mp sid_zero_subgraph_example).2.2

theorem order_mono_check_iff_example :
    isNonDecreasingCheck 2 [1, 2] = true ↔ ([1, 2] : List Int).length = 2 ∧ IsNonDecreasing 2 [1, 2] :=
  isNonDecreasingCheck_iff 2 [1, 2]

theorem ieee754_decodeF64_opt_spec_one :
    decodeF64? 0x3FF0000000000000 = some (4503599627370496, -52) := by
  simpa using decodeF64?_spec 0x3FF0000000000000

theorem ieee754_decodeF32_opt_spec_inf :
    decodeF32? 0x7F800000 = none := by
  simpa using decodeF32?_spec 0x7F800000

/-! ### 17. Counterfactual Rejection Coverage -/

/-- `lpDualCheck`: rejects negative inequality dual multiplier `yIneq = [-1]` even when stationarity holds. -/
theorem lp_dual_rejects_neg_y_ineq :
    lpDualCheck 1 1 0 [-1] [[1]] [] [-1] [] [0] [0] = false := rfl

/-- `longestPathCheck`: rejects suboptimal walk `0 -> 2` (weight 4 < `earliest[2] = 5`) on a valid DAG. -/
theorem longest_path_rejects_suboptimal_walk :
    longestPathCheck [(0, 1, 2), (1, 2, 3), (0, 2, 4)] 0 2 [(0, 2, 4)] [0, 2, 5] = false := rfl

/-- `directedCycleCheck`: rejects empty `k = 0` self-vertex witness and non-closed path. -/
theorem directed_cycle_rejects_zero_len :
    directedCycleCheck 2 [[false, true], [true, false]] [0] 0 = false := rfl

theorem directed_cycle_rejects_unclosed_path :
    directedCycleCheck 2 [[false, true], [false, false]] [0, 1] 1 = false := rfl

/-- `activeTrailCheck`: rejects `0 -> 2 <- 1` in `colAdj` when collider `2` has no conditioned descendant. -/
theorem active_trail_rejects_blocked_collider :
    activeTrailCheck 4 colAdj [false, false, false, false] 0 1 2
      [0, 2, 1] [true, false] [0, 0] [[], []] = false := rfl

/-- `backdoorCheck`: rejects adjustment set containing a descendant of `x` (`y = 3`). -/
theorem backdoor_rejects_descendant_in_adj_set :
    backdoorCheck 4 twoConfAdj twoConfMut [0, 1, 2, 3] [0, 1, 2, 3] 2 3
      [false, false, true, false] [true, true, false, true] [false, false, true, true]
      [true, true, false, true] [true, true, false, false] [false, false, false, false] = false := rfl

/-- `minimalBackdoorCheck`: valid backdoor holds, but removing active-trail witness for `z = 0` fails minimality. -/
theorem minimal_backdoor_rejects_missing_minimality_witness :
    minimalBackdoorCheck 4 twoConfAdj twoConfMut [0, 1, 2, 3] [0, 1, 2, 3] 2 3
      [false, false, true, false] [true, true, false, false] [false, false, true, true]
      [true, true, false, false] [true, true, false, false] [false, false, false, false]
      [0, 2, 0, 0]
      [[], [2, 1, 3], [], []]
      [[], [false, true, false], [], []]
      [[], [0, 0], [], []]
      [[], [[], []], [], []] = false := rfl

/-- `sidZeroCheck`: rejects reversed 2-node DAGs `G: 0 -> 1` vs `H: 1 -> 0` (`G ⊈ H`). -/
theorem sid_zero_rejects_reversed_dags :
    sidZeroCheck 2
      [[false, true], [false, false]]
      [[false, false], [true, false]]
      [0, 1] [0, 1] [1, 0] [1, 0]
      [[[false, false], [false, false]], [[false, true], [false, false]]]
      [[true, false], [false, true]]
      [[true, true], [false, true]]
      [[false, false], [false, false]]
      [[true, false], [false, true]]
      [[false, false], [false, false]] = false := rfl

/-- `bhFdrCheck`: rejects slack `q = [90, 90]` violating tightness for `p = [40, 80]`, `scale = 100`. -/
theorem bh_fdr_rejects_loose_q_envelope :
    bhFdrCheck 2 100 [40, 80] [90, 90] = false := rfl

/-- `wasserstein1dCheck`: rejects unsorted second sample `v = [3, 1]`. -/
theorem wasserstein1d_rejects_unsorted_v :
    WorldFold.Wasserstein.wasserstein1dCheck 2 [1, 2] [3, 1] = false := rfl

/-- `crpsCheck`: rejects unsorted ensemble `x = [3, 1, 2]`. -/
theorem crps_rejects_unsorted_ensemble :
    WorldFold.Crps.crpsCheck 3 [3, 1, 2] = false := rfl

/-- `minCvarDualScaledCheck`: exercises `lamScale = 2 > 1` upper-bound guard (`lam[0] = 3 > lamScale`). -/
theorem min_cvar_scaled_rejects_lam_above_scale :
    minCvarDualScaledCheck 2 1 [[4], [4]] 3 2 (-4) [3, 0] = false := rfl

theorem min_cvar_scaled_rejects_nonpos_scale :
    minCvarDualScaledCheck 2 1 [[4], [4]] 1 0 (-4) [1, 0] = false := rfl

/-- `didEstimatorCheck`: rejects arithmetic mismatch `(10 - 4) - (5 - 2) = 3 ≠ 4`. -/
theorem did_rejects_wrong_tau :
    WorldFold.CausalPit.didEstimatorCheck 10 4 5 2 4 = false := rfl

/-- `ivWaldCheck`: rejects zero first-stage denominator `den = 0` even when `den * beta = num * scale`. -/
theorem iv_wald_rejects_zero_denominator :
    WorldFold.CausalPit.ivWaldCheck 0 0 0 1 0 = false := rfl

/-- `f64VecBridgeCheck`: rejects qNaN element and mismatched vector length. -/
theorem f64_vec_bridge_rejects_nan :
    f64VecBridgeCheck 2 (-52) [0x3FF0000000000000, 0x7FF8000000000000] [4503599627370496, 0] = false := rfl

theorem f64_vec_bridge_rejects_short_vec :
    f64VecBridgeCheck 2 (-52) [0x3FF0000000000000] [4503599627370496, 0] = false := rfl

/-- `f64MatBridgeCheck`: rejects `+Inf` in a non-first row (tests `bridgeMatSteps` recursion). -/
theorem f64_mat_bridge_rejects_second_row_inf :
    f64MatBridgeCheck 2 1 (-52) [[0x3FF0000000000000], [0x7FF0000000000000]]
      [[4503599627370496], [0]] = false := rfl

/-- `f32VecBridgeCheck`: rejects `+Inf` in binary32 vector bridge. -/
theorem f32_vec_bridge_rejects_pos_inf :
    f32VecBridgeCheck 2 (-23) [0x3F800000, 0x7F800000] [8388608, 0] = false := rfl

/-- `f32MatBridgeCheck`: rejects ragged second row in binary32 matrix bridge. -/
theorem f32_mat_bridge_rejects_ragged_second_row :
    f32MatBridgeCheck 2 2 (-23)
      [[0x3F800000, 0x3F800000], [0x3F800000]]
      [[8388608, 8388608], [8388608, 8388608]] = false := rfl

/-- `vecShapeCheck` & `matShapeCheck`: reject wrong length and ragged matrix row. -/
theorem vec_shape_rejects_short_list :
    vecShapeCheck ([1, 2] : List Int) 3 = false := rfl

theorem mat_shape_rejects_ragged_row :
    matShapeCheck ([[1, 2], [3]] : List (List Int)) 2 2 = false := rfl

/-- `qpExactGlobalOptCheck`: rejects non-PSD `Q = [[-1]]` even when stationarity at `w = [0]` holds. -/
theorem qp_exact_global_opt_rejects_non_psd_Q :
    WorldFold.QpKkt.qpExactGlobalOptCheck 1 0 0 [[-1]] [[1]] [0] [-1] [1] [0] [] [] [] [] [] [] = false := rfl

/-- `Compose.absErrLe_iff_absDiffInt_le`: bridges `AbsErrLe` to `absDiffInt ≤ eps`. -/
theorem compose_abs_err_iff_example :
    WorldFold.absDiffInt 7 10 ≤ (3 : Int) :=
  (WorldFold.Compose.absErrLe_iff_absDiffInt_le (a := 7) (b := 10) (eps := 3)).mp
    ⟨by omega, by omega⟩

#print axioms compose_abs_err_iff_example

#print axioms farkas_infeasible_rat_example
#print axioms cholesky_exact_A_symm_example
#print axioms ldl_exact_A_symm_example
#print axioms sid_zero_implies_subgraph_example
#print axioms order_mono_check_iff_example
#print axioms ieee754_decodeF64_opt_spec_one
#print axioms ieee754_decodeF32_opt_spec_inf

#print axioms kalman_joseph_full_rect_example
#print axioms lora_merge_rect_example
#print axioms ledger_conserved_example
#print axioms ledger_closed_invariant_example
#print axioms ledger_empty_period_boundary
#print axioms causal_propagation_example

#print axioms order_mono_empty
#print axioms ols_global_opt_example
#print axioms farkas_with_equality_branch
#print axioms lp_all_four_duals_active
#print axioms lp_weak_dual_lower_bound_example
#print axioms assignment_square_pos_v
#print axioms assignment_rect_nontrivial_v
#print axioms shortest_path_negative_edges
#print axioms max_flow_nontrivial_internal_cut
#print axioms dsep_collider_blocked
#print axioms active_trail_descendant_opens_collider
#print axioms minimal_backdoor_two_confounders
#print axioms spline_single_segment
#print axioms bh_fdr_scale_cap_branch
#print axioms ieee754_f64_shift_64_boundary_pass
#print axioms ieee754_f32_min_subnormal
#print axioms compose_chain_certs3_example
#print axioms compose_error_budget_add_example
#print axioms compose_vec_error_budget_add_example

end Examples.EdgeCasesAndBoundaries
