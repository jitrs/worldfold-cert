import WorldFold

set_option autoImplicit false

/-!
  Official Lean 4.33.0 verification & anti-vacuity gallery for core optimization, graph, and IEEE-754 bridge kernels:
  - `WorldFold.LpDual` (`LpGlobalOpt`, `LpInfeasible`, `LpLowerBoundRat`, `LpInfeasibleRat`)
  - `WorldFold.NetworkGraph` (`ShortestPathOptimal`, `¬ ∃ pi, IsShortestPotential`,
    `LongestPathOptimal`, `MaxFlowMinCutOptimal`, `MinCostFlowOptimal`)
  - `WorldFold.Ieee754` (`F64VecBridge`, `F64MatBridge`, `F32VecBridge`, `F32MatBridge`, NaN/Inf/shift rejection)
  - `WorldFold.QpKkt` (`QpExactGlobalOpt` atomic `Q = L Lᵀ` + exact KKT)
  - `WorldFold.StatsRisk` (`MinCvarLowerBoundScaled` fractional dual weights)
  - `WorldFold.Basic` (`VecShape`, `MatShape`)
  - `WorldFold.Compose` (`ChainedCert` with IEEE-754 bridge → `Cholesky`, `error_budget_lipschitz`)
-/

namespace Examples.CoreKernelsAndBridge

open WorldFold
open WorldFold.LpDual
open WorldFold.NetworkGraph
open WorldFold.Ieee754
open WorldFold.Cholesky
open WorldFold.QpKkt
open WorldFold.StatsRisk
open WorldFold.Compose

/-! ### 1. General LP Strong Duality (`LpGlobalOpt`) & Infeasibility (`LpInfeasible`) -/

-- Minimize 2*x0 + 3*x1 s.t. x0 + x1 = 10, 0 ≤ x0 ≤ 6, 0 ≤ x1 ≤ 10.
-- Optimal: x* = [6, 4], obj = 24.
-- Dual: yEq = [-3], zLo = [0, 0], zHi = [1, 0]:
--   stationarity: j=0: 2 + (-3)*1 - 0 + 1 = 0; j=1: 3 + (-3)*1 - 0 + 0 = 0
--   dualObj = -((-3)*10) + 0 - (1*6) = 30 - 6 = 24.
theorem lp_global_opt_example :
    LpGlobalOpt 2 0 1
      [2, 3] [] [] [[1, 1]] [10] [0, 0] [6, 10] [6, 4] :=
  lpOptCheck_sound 2 0 1
    [2, 3] [] [] [[1, 1]] [10] [0, 0] [6, 10] [6, 4]
    [] [-3] [0, 0] [1, 0]
    rfl

-- Infeasible LP: x0 + x1 = 20 with 0 ≤ x0 ≤ 6, 0 ≤ x1 ≤ 10.
-- Dual with c = 0: yEq = [-1], zLo = [0, 0], zHi = [1, 1] → dualObj = 20 - 16 = 4 > 0.
theorem lp_infeasible_example :
    LpInfeasible 2 0 1
      [] [] [[1, 1]] [20] [0, 0] [6, 10] :=
  lpInfeasibleCheck_sound 2 0 1
    [] [] [[1, 1]] [20] [0, 0] [6, 10]
    [] [-1] [0, 0] [1, 1]
    rfl

/-! ### 2. NetworkGraph: Shortest Path, Negative Cycle, Longest Path (CPM), Max-Flow Min-Cut, Min-Cost Flow -/

def spEdges : List WEdge := [(0, 1, 2), (1, 2, 3), (0, 2, 7)]

theorem shortest_path_example :
    ShortestPathOptimal spEdges 0 2 [(0, 1, 2), (1, 2, 3)] :=
  shortestPath_sound spEdges 0 2 [(0, 1, 2), (1, 2, 3)] [0, 2, 5] rfl

def arbEdges : List WEdge := [(0, 1, 1), (1, 2, -3), (2, 0, 1)]

theorem neg_cycle_refutation_example :
    ¬ ∃ pi : Nat → Int, IsShortestPotential arbEdges pi :=
  negCycle_refutes_potential arbEdges 0 [(0, 1, 1), (1, 2, -3), (2, 0, 1)] rfl

def staEdges : List WEdge := [(0, 1, 4), (1, 3, 5), (0, 2, 3), (2, 3, 4)]

theorem longest_path_cpm_example :
    LongestPathOptimal staEdges 0 3 [(0, 1, 4), (1, 3, 5)] :=
  longestPath_sound staEdges 0 3 [(0, 1, 4), (1, 3, 5)] [0, 4, 3, 9] rfl

def flowCap : List (List Int) :=
  [[0, 5, 4, 0],
   [0, 0, 2, 3],
   [0, 0, 0, 6],
   [0, 0, 0, 0]]

def flowStar : List (List Int) :=
  [[0, 5, 4, 0],
   [0, 0, 2, 3],
   [0, 0, 0, 6],
   [0, 0, 0, 0]]

-- Cut S = {0}, T = {1, 2, 3}: cap(S, T) = 5 + 4 = 9 = flowValue(fStar).
theorem max_flow_min_cut_example :
    MaxFlowMinCutOptimal 4 flowCap 0 3 flowStar [true, false, false, false] :=
  maxFlowMinCut_sound 4 flowCap 0 3 flowStar [true, false, false, false] rfl

def mcfCap : List (List Int) := [[0, 4, 3], [0, 0, 5], [0, 0, 0]]
def mcfCost : List (List Int) := [[0, 2, 6], [0, 0, 3], [0, 0, 0]]
def mcfSupply : List Int := [5, 0, -5]
def mcfFlow : List (List Int) := [[0, 4, 1], [0, 0, 4], [0, 0, 0]]
-- Dual: pi = [6, 3, 0], z[0,1] = 1 (all other z = 0):
--   reduced costs: (0,1): 2 - 6 + 3 + 1 = 0; (0,2): 6 - 6 + 0 + 0 = 0; (1,2): 3 - 3 + 0 + 0 = 0
--   dualObj = 6*5 + 0 + 0 - (1*4) = 26 = flowCost(4*2 + 1*6 + 4*3 = 26).
theorem min_cost_flow_example :
    MinCostFlowOptimal 3 mcfCap mcfCost mcfSupply mcfFlow :=
  minCostFlow_sound 3 mcfCap mcfCost mcfSupply mcfFlow
    [6, 3, 0] [[0, 1, 0], [0, 0, 0], [0, 0, 0]] rfl

/-! ### 3. IEEE-754 Boundary Bridge (`UInt64`/`UInt32`) + Chained `Cholesky` SPD -/

-- Raw IEEE-754 binary64 bits for [[4.0, 2.0], [2.0, 5.0]]:
--   4.0 = 0x4010000000000000 (mant = 2^52, exp2 = -50)
--   2.0 = 0x4000000000000000 (mant = 2^52, exp2 = -51)
--   5.0 = 0x4014000000000000 (mant = 2^52 + 2^50 = 5 * 2^50, exp2 = -50)
-- With eBase = -52, exact scaled values are [4*2^52, 2*2^52; 2*2^52, 5*2^52].
-- Or simpler: 0x4010000000000000 with eBase = -51 gives:
--   4.0 -> 2^52 * 2^1 = 9007199254740992, 2.0 -> 2^52 = 4503599627370496.
-- Even cleaner for exact SPD Cholesky: raw f64 bits for [[1.0, 0.0], [0.0, 1.0]]
--   1.0 = 0x3FF0000000000000 (mant = 2^52 = 4503599627370496, exp2 = -52)
--   0.0 = 0x0000000000000000 (mant = 0)
def rawIdF64 : List (List UInt64) :=
  [[0x3FF0000000000000, 0x0000000000000000],
   [0x0000000000000000, 0x3FF0000000000000]]

def scaledIdMat : List (List Int) :=
  [[4503599627370496, 0],
   [0, 4503599627370496]]

-- L = [[2^26, 0], [0, 2^26]] = [[67108864, 0], [0, 67108864]], L Lᵀ = [[2^52, 0], [0, 2^52]].
def cholIdL : List (List Int) :=
  [[67108864, 0],
   [0, 67108864]]

theorem ieee754_bridge_to_cholesky_spd_example :
    ChainedCertDep
      (fun M : ScaledIntMat => M.m = 2 ∧ M.n = 2 ∧ M.eBase = -52 ∧ F64MatBridge 2 2 M.eBase rawIdF64 M.values)
      (fun M : ScaledIntMat => CholeskySpdSpec 2 M.values cholIdL 1 0)
      { m := 2, n := 2, eBase := -52, values := scaledIdMat }
      { m := 2, n := 2, eBase := -52, values := scaledIdMat } :=
  chain_certs_dep
    ⟨rfl, rfl, rfl, f64MatBridge_sound 2 2 (-52) rawIdF64 scaledIdMat rfl⟩
    rfl
    (cholesky_spd_sound 2 scaledIdMat cholIdL 1 0 rfl)

-- IEEE-754 binary32 vector bridge: [1.5f32 = 0x3FC00000, -0.5f32 = 0xBF000000, 0.0f32 = 0x00000000]
--   1.5f32: eb=127, fb=2^22, mag=3*2^22, exp2=-23; at eBase=-24: 3*2^22 * 2^1 = 25165824
--  -0.5f32: eb=126, fb=0,    mag=2^23,   exp2=-24; at eBase=-24: -2^23 = -8388608
theorem ieee754_f32_vec_bridge_example :
    F32VecBridge 3 (-24) [0x3FC00000, 0xBF000000, 0x00000000] [25165824, -8388608, 0] :=
  f32VecBridge_sound 3 (-24) [0x3FC00000, 0xBF000000, 0x00000000] [25165824, -8388608, 0] rfl

-- Anti-vacuity: NaN, +Inf, and shift > 64 are strictly rejected by the bridge checker.
theorem ieee754_rejects_nan : f64AlignedCheck (-52) 0x7FF8000000000000 0 = false := rfl
theorem ieee754_rejects_inf : f64AlignedCheck (-52) 0x7FF0000000000000 0 = false := rfl
theorem ieee754_rejects_excessive_shift : f64AlignedCheck (-200) 0x3FF0000000000000 0 = false := rfl

/-! ### 4. Compose Error-Budget Lipschitz Chaining -/

theorem compose_lipschitz_example :
    AbsErrLe 205 ((fun z : Int => 2 * z) 100) 10 :=
  error_budget_lipschitz (f := fun z : Int => 2 * z)
    (x := 102) (xStar := 100) (y := 205)
    (L := 2) (eps1 := 3) (eps2 := 4)
    (by unfold AbsErrLe; omega)
    (fun a b eps h => by unfold AbsErrLe at h ⊢; dsimp only; omega)
    (by unfold AbsErrLe; omega)

/-! ### 5. Additional Kernels: Atomic `QpExactGlobalOpt`, `VecShape`/`MatShape`, `F32MatBridge`, Scaled CVaR & Rational LP -/

theorem vec_shape_example : VecShape [10, 20, 30] 3 :=
  vecShape_sound [10, 20, 30] 3 rfl

theorem mat_shape_example : MatShape [[1, 2], [3, 4]] 2 2 :=
  matShape_sound [[1, 2], [3, 4]] 2 2 rfl

theorem f32_mat_bridge_example :
    F32MatBridge 2 2 (-23)
      [[0x3F800000, 0x00000000], [0x00000000, 0x40000000]]
      [[8388608, 0], [0, 16777216]] :=
  f32MatBridge_sound 2 2 (-23)
    [[0x3F800000, 0x00000000], [0x00000000, 0x40000000]]
    [[8388608, 0], [0, 16777216]] rfl

-- Fractional-dual Min-CVaR: T=2, n=2, R=[[4, 2], [4, 6]], lamScale=2, lam=[2, 1], denom=3, gamma=-12
theorem min_cvar_scaled_example :
    MinCvarLowerBoundScaled 2 2 [[4, 2], [4, 6]] 3 2 10 (-12) :=
  min_cvar_dual_scaled_sound 2 2 [[4, 2], [4, 6]] 3 2 10 (-12) [2, 1] rfl

-- Atomic Exact Convex QP Global Optimality (Q = L Lᵀ = I₂, c = [-2, -4], box [0, 10], w = [2, 4])
theorem qp_exact_global_opt_example :
    QpExactGlobalOpt 2 0 0 [[1, 0], [0, 1]] [[1, 0], [0, 1]] [-2, -4] [0, 0] [10, 10] [2, 4] [] [] [] [] :=
  qp_exact_global_opt_sound 2 0 0
    [[1, 0], [0, 1]] [[1, 0], [0, 1]] [-2, -4] [0, 0] [10, 10] [2, 4]
    [] [] [] [] [] [] rfl

theorem lp_lower_bound_rat_example :
    LpLowerBoundRat 2 0 1 [2, 3] [] [] [[1, 1]] [10] [0, 0] [6, 10]
      (lpDualObj 2 0 1 [] [10] [0, 0] [6, 10] [] [-3] [0, 0] [1, 0]) :=
  lpDualCheck_sound_rat 2 0 1 [2, 3] [] [] [[1, 1]] [10] [0, 0] [6, 10] [] [-3] [0, 0] [1, 0] rfl

theorem lp_infeasible_rat_example :
    LpInfeasibleRat 2 0 1 [] [] [[1, 1]] [20] [0, 0] [6, 10] :=
  lpInfeasibleCheck_sound_rat 2 0 1 [] [] [[1, 1]] [20] [0, 0] [6, 10] [] [-1] [0, 0] [1, 1] rfl

#print axioms lp_global_opt_example
#print axioms lp_infeasible_example
#print axioms shortest_path_example
#print axioms neg_cycle_refutation_example
#print axioms longest_path_cpm_example
#print axioms max_flow_min_cut_example
#print axioms min_cost_flow_example
#print axioms ieee754_bridge_to_cholesky_spd_example
#print axioms ieee754_f32_vec_bridge_example
#print axioms ieee754_rejects_nan
#print axioms ieee754_rejects_inf
#print axioms ieee754_rejects_excessive_shift
#print axioms compose_lipschitz_example
#print axioms vec_shape_example
#print axioms mat_shape_example
#print axioms f32_mat_bridge_example
#print axioms min_cvar_scaled_example
#print axioms qp_exact_global_opt_example
#print axioms lp_lower_bound_rat_example
#print axioms lp_infeasible_rat_example

end Examples.CoreKernelsAndBridge
