import WorldFold

/-!
  Certificate Gallery — End-to-end optimization, linear algebra, graph, and statistics certificates
  verified directly by the official Lean 4.33.0 kernel (zero `sorry`, zero `native_decide`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Examples.OptimAndStats

theorem spec_version_ok : WorldFold.specVersion = "worldfold-v1" := rfl

-- 1. Farkas Infeasibility: no x > 0 satisfies x0 + x1 ≤ 0
theorem farkas_example :
    WorldFold.Farkas.FarkasInfeasible 2 1 0 [[1, 1]] [] :=
  WorldFold.Farkas.farkas_infeasible_sound 2 1 0 [[1, 1]] [] [1] [] rfl

-- 2. Cholesky SPD: A = [[4, 2], [2, 5]], L = [[2, 0], [1, 2]] => L Lᵀ is Positive Definite
theorem cholesky_example :
    WorldFold.Cholesky.CholeskySpdSpec 2 [[4, 2], [2, 5]] [[2, 0], [1, 2]] 1 0 :=
  WorldFold.Cholesky.cholesky_spd_sound 2 [[4, 2], [2, 5]] [[2, 0], [1, 2]] 1 0 rfl

-- 3. Convex QP KKT: min x0^2 + x1^2 - 4 x0 - 2 x1 s.t. x0 + x1 = 2, x0 ≤ 1, 0 ≤ x ≤ 5
theorem qp_kkt_example :
    WorldFold.QpKkt.QpKktSpec 2 1 1
      [[2, 0], [0, 2]] [-4, -2] [0, 0] [5, 5] [1, 1]
      [[1, 1]] [2] [0] [[1, 0]] [1] [2] 1 0 0 0 0 :=
  WorldFold.QpKkt.qp_kkt_sound 2 1 1
    [[2, 0], [0, 2]] [-4, -2] [0, 0] [5, 5] [1, 1]
    [[1, 1]] [2] [0] [[1, 0]] [1] [2] 1 0 0 0 0 rfl

-- 4. Pearl Backdoor Criterion on Confounder DAG (Z=0 -> X=1, Z=0 -> Y=2, X=1 -> Y=2)
def confAdj : List (List Bool) :=
  [[false, true, true], [false, false, true], [false, false, false]]

def confMutAdj : List (List Bool) :=
  [[false, true, true], [false, false, false], [false, false, false]]

theorem backdoor_example :
    WorldFold.GraphCausal.SatisfiesBackdoor 3 confAdj confMutAdj 1 2 [true, false, false] :=
  WorldFold.GraphCausal.backdoor_sound 3 confAdj confMutAdj
    [0, 1, 2] [0, 1, 2] 1 2
    [false, true, false] [true, false, false] [false, true, true]
    [true, false, false] [true, true, false] [false, false, false] rfl

-- 5. Linear Sum Assignment (2x3 Rectangular) Global Optimality over all valid matchings
theorem assignment_example :
    WorldFold.Assignment.AssignmentOptimal 2 3 [[2, 5, 1], [4, 1, 3]] [2, 1] :=
  WorldFold.Assignment.assignment_dual_sound 2 3 [[2, 5, 1], [4, 1, 3]] [2, 1] [1, 1] [0, 0, 0] rfl

-- 6. Directed Cycle Refutation (¬ IsDag)
def cycleAdj : List (List Bool) :=
  [[false, true, false], [false, false, true], [true, false, false]]

theorem cycle_refutation_example :
    ¬ WorldFold.GraphCausal.IsDag 3 cycleAdj :=
  WorldFold.GraphCausal.directed_cycle_sound 3 cycleAdj [0, 1, 2, 0] 3 rfl

-- 7. Ridge Regression Strict Unique Global Optimality & Kalman Joseph PSD
theorem ridge_example :
    WorldFold.RegKalman.RidgeUniqueOpt 2 2 [[1, 0], [0, 1]] [3, 6] 2 [1, 2] :=
  WorldFold.RegKalman.ridge_normal_eq_sound 2 2 [[1, 0], [0, 1]] [3, 6] 2 [1, 2] rfl

theorem kalman_joseph_example :
    WorldFold.RegKalman.IsPsdMat 2 [[13, 2], [2, 2]] :=
  WorldFold.RegKalman.kalman_joseph_psd_sound 2 1
    [[1, 0], [0, 1]] [[2, 0], [1, 1]] [[1], [0]] [[3]] [[13, 2], [2, 2]] rfl

-- 8. BH-FDR Exact Tightness & Min-CVaR LP Dual Global Lower Bound
theorem bh_fdr_example :
    WorldFold.StatsRisk.BhFdrSpec 3 100 [10, 20, 60] [30, 30, 60] :=
  WorldFold.StatsRisk.bh_fdr_sound 3 100 [10, 20, 60] [30, 30, 60] rfl

theorem min_cvar_example :
    WorldFold.StatsRisk.MinCvarLowerBound 3 2 [[-10, -5], [-2, -4], [5, 3]] 1 10 5 :=
  WorldFold.StatsRisk.min_cvar_dual_sound 3 2 [[-10, -5], [-2, -4], [5, 3]] 1 10 5 [1, 0, 0] rfl

-- 9. 1D Wasserstein-1 KR Weak Duality & n! Comonotone Global Optimality
theorem wasserstein1d_example :
    WorldFold.Wasserstein.Wasserstein1dOptimal 4 [-3, 0, 4, 9] [-1, 2, 2, 7] :=
  WorldFold.Wasserstein.wasserstein1d_sound 4 [-3, 0, 4, 9] [-1, 2, 2, 7] rfl

-- 10. Empirical CRPS: O(m log m) sorted spread equivalence & non-negativity
theorem crps_example :
    WorldFold.Crps.CrpsSpec 4 [-2, 1, 3, 8] 2 :=
  WorldFold.Crps.crps_sound 4 [-2, 1, 3, 8] 2 rfl

-- 11. Natural Cubic Spline C⁰/C¹/C² continuity & natural boundaries (2-segment linear/cubic)
-- Segment 0 on [0, 1]: S0(t) = 0 + t + 0*t² + 1*t³ => S0(0)=0, S0(1)=2, S0'(1)=4, S0''(0)=0, S0''(1)=6
-- Segment 1 on [0, 1]: S1(t) = 2 + 4t + 3*t² - 1*t³ => S1(0)=2, S1(1)=8, S1'(0)=4, S1''(0)=6, S1''(1)=0
theorem cubic_spline_example :
    WorldFold.Spline.NaturalCubicSplineSpec 2 [1, 1] [0, 2, 8] [0, 2] [1, 4] [0, 3] [1, -1] :=
  WorldFold.Spline.natural_cubic_spline_sound 2 [1, 1] [0, 2, 8] [0, 2] [1, 4] [0, 3] [1, -1] rfl

-- 12. Structural Intervention Distance SID(G, G) = 0 on 2-node DAG (0 -> 1)
def twoDag : List (List Bool) := [[false, true], [false, false]]
def twoMutGs : List (List (List Bool)) :=
  [[[false, false], [false, false]], [[false, true], [false, false]]]
def twoSeeds : List (List Bool) := [[true, false], [false, true]]
def twoDescs : List (List Bool) := [[true, true], [false, true]]
def twoHcds : List (List Bool) :=
  [[false, false], [true, false]]
def twoVisUps : List (List Bool) :=
  [[false, false], [true, false]]
def twoVisDowns : List (List Bool) :=
  [[false, false], [false, false]]

theorem sid_zero_example :
    WorldFold.GraphCausal.SidZero 2 twoDag twoDag :=
  WorldFold.GraphCausal.sid_zero_sound 2 twoDag twoDag [0, 1] [0, 1] [0, 1] [0, 1]
    twoMutGs twoSeeds twoDescs twoHcds twoVisUps twoVisDowns rfl

-- 13. Zero-cost Simplex Euclidean Projection Global Optimality Corollary (via QpKkt with Q = I = I Iᵀ)
-- Project v = [5, 1] onto simplex {w >= 0, w0 + w1 = 2} => w* = [2, 0] with tau = -3 (gradL = [-3+3, -1+3] = [0, 2])
theorem simplex_proj_global_opt_example :
    ∀ w' : Nat → Int,
      (∀ i, i < 2 → 0 ≤ w' i ∧ w' i ≤ 2) →
      WorldFold.rangeSum 2 (fun j => WorldFold.matGet [[1, 1]] 0 j * w' j) = 2 →
      WorldFold.QpKkt.quadObj2 2 [[1, 0], [0, 1]] [-5, -1] (WorldFold.vecGet [2, 0]) ≤
        WorldFold.QpKkt.quadObj2 2 [[1, 0], [0, 1]] [-5, -1] w' := by
  intro w' hbox heq
  apply WorldFold.QpKkt.qp_exact_global_opt 2 1 0
    [[1, 0], [0, 1]] [[1, 0], [0, 1]] [-5, -1] [0, 0] [2, 2] [2, 0]
    [[1, 1]] [2] [3] [] [] []
  · intro i j hi hj
    have h0 : i = 0 ∨ i = 1 := by omega
    have h1 : j = 0 ∨ j = 1 := by omega
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rfl
  · exact WorldFold.QpKkt.qp_kkt_sound 2 1 0
      [[1, 0], [0, 1]] [-5, -1] [0, 0] [2, 2] [2, 0]
      [[1, 1]] [2] [3] [] [] [] 1 0 0 0 0 rfl
  · intro i hi
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> exact hbox _ hi
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; exact heq
  · intro k hk; exact False.elim (Nat.not_lt_zero _ hk)

end Examples.OptimAndStats

#print axioms Examples.OptimAndStats.farkas_example
#print axioms Examples.OptimAndStats.cholesky_example
#print axioms Examples.OptimAndStats.qp_kkt_example
#print axioms Examples.OptimAndStats.backdoor_example
#print axioms Examples.OptimAndStats.assignment_example
#print axioms Examples.OptimAndStats.cycle_refutation_example
#print axioms Examples.OptimAndStats.ridge_example
#print axioms Examples.OptimAndStats.kalman_joseph_example
#print axioms Examples.OptimAndStats.bh_fdr_example
#print axioms Examples.OptimAndStats.min_cvar_example
#print axioms Examples.OptimAndStats.wasserstein1d_example
#print axioms Examples.OptimAndStats.crps_example
#print axioms Examples.OptimAndStats.cubic_spline_example
#print axioms Examples.OptimAndStats.sid_zero_example
#print axioms Examples.OptimAndStats.simplex_proj_global_opt_example
