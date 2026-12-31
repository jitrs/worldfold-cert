import WorldFold

/-!
  `Examples.ScaleBench` — Real-scale (`n = 16`, nontrivial 53-bit `f64` matrices, `ℚⁿ` rational
  duality, `tol > 0` QP approximate suboptimality, hoisted `SidZero`) benchmark & regression suite.

  IMPORTANT: Runs under DEFAULT `maxRecDepth` and DEFAULT `maxHeartbeats` (NO option overrides!).
-/

set_option autoImplicit false

namespace Examples.ScaleBench

open WorldFold
open WorldFold.Cholesky
open WorldFold.LpDual
open WorldFold.QpKkt
open WorldFold.RegKalman
open WorldFold.ConformalPava
open WorldFold.NetworkGraph
open WorldFold.Ieee754
open WorldFold.Compose

/-! ### 1. `n = 16` Nontrivial Bidiagonal Cholesky (`L Lᵀ = A`, Exact Input `A` PD!) -/

-- L[i, i] = 2, L[i, i-1] = -1 (for i ≥ 1), else 0.
-- Then A = L Lᵀ is the classic 16x16 tridiagonal SPD matrix:
--   A[0,0] = 4, A[i,i] = 5 (i ≥ 1), A[i,i-1] = A[i-1,i] = -2.
def chol16L : List (List Int) :=
  (List.range 16).map fun i =>
    (List.range 16).map fun j =>
      if i == j then 2 else if j + 1 == i then -1 else 0

def chol16A : List (List Int) :=
  (List.range 16).map fun i =>
    (List.range 16).map fun j =>
      if i == j then (if i == 0 then 4 else 5)
      else if i + 1 == j || j + 1 == i then -2
      else 0

theorem scale16_cholesky_spd :
    CholeskySpdSpec 16 chol16A chol16L 1 0 :=
  cholesky_spd_sound 16 chol16A chol16L 1 0 rfl

-- Proves the INPUT matrix `chol16A` ITSELF is strictly positive definite: ∀ x ≠ 0, xᵀ A x > 0!
theorem scale16_input_A_strictly_pd :
    ∀ x : Nat → Int, (∃ i, i < 16 ∧ x i ≠ 0) → 0 < quadFormA 16 chol16A x :=
  cholesky_exact_A_pd 16 chol16A chol16L 1 scale16_cholesky_spd

/-! ### 2. `n = 16` General LP Global Optimality over ALL Rational Vectors `ℚ¹⁶` -/

-- Minimize ∑_{j=0}^{15} (j + 1) * x_j s.t. ∑ x_j = 18, x_0 ≤ 5, 0 ≤ x_j ≤ 6.
-- Optimal: x* = [5, 6, 6, 1, 0, ..., 0], obj = 5 + 12 + 18 + 4 = 39.
-- Dual: yIneq = [3], yEq = [-4], zLo = [0,0,0,0, 1,2,3,4,5,6,7,8,9,10,11,12], zHi = [0,2,1,0, 0..0]
-- Stationarity j=0: 1 + 3 - 4 = 0; j=1: 2 - 4 + 2 = 0; j=2: 3 - 4 + 1 = 0; j=3: 4 - 4 = 0;
--   j≥4: (j+1) - 4 - (j-3) = 0.
-- dualObj = -3*5 - (-4)*18 + 0 - (2*6 + 1*6) = -15 + 72 - 18 = 39 = lpObj!
def lp16C : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
def lp16AIneq : List (List Int) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def lp16AEq : List (List Int) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
def lp16Lb : List Int := List.replicate 16 0
def lp16Ub : List Int := List.replicate 16 6
def lp16X : List Int := [5, 6, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def lp16ZLo : List Int := [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def lp16ZHi : List Int := [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem scale16_lp_global_opt_rat :
    LpGlobalOptRat 16 1 1 lp16C lp16AIneq [5] lp16AEq [18] lp16Lb lp16Ub lp16X :=
  lpOptCheck_sound_rat 16 1 1 lp16C lp16AIneq [5] lp16AEq [18] lp16Lb lp16Ub lp16X
    [3] [-4] lp16ZLo lp16ZHi rfl

/-! ### 3. `n = 16` Weighted Directed Graph Shortest Path (with shortcuts) -/

def sp16Edges : List WEdge :=
  ((List.range 15).map fun i => (i, i + 1, (3 : Int))) ++
  [(0, 4, 10), (4, 8, 10), (8, 12, 10), (12, 15, 7)]

def sp16Dist : List Int :=
  [0, 3, 6, 9, 10, 13, 16, 19, 20, 23, 26, 29, 30, 33, 36, 37]

def sp16Walk : List WEdge := [(0, 4, 10), (4, 8, 10), (8, 12, 10), (12, 15, 7)]

theorem scale16_shortest_path :
    ShortestPathOptimal sp16Edges 0 15 sp16Walk :=
  shortestPath_sound sp16Edges 0 15 sp16Walk sp16Dist rfl

/-! ### 4. Nontrivial Dense 53-bit `f64` Matrix `[[4.0, 2.0], [2.0, 5.0]]` → `Cholesky` Exact `A` PD -/

-- Raw IEEE-754 binary64 bits for [[4.0, 2.0], [2.0, 5.0]]:
--   4.0 = 0x4010000000000000 (mant = 2^52, exp2 = -50) -> at eBase = -52: 4 * 2^52 = 18014398509481984
--   2.0 = 0x4000000000000000 (mant = 2^52, exp2 = -51) -> at eBase = -52: 2 * 2^52 = 9007199254740992
--   5.0 = 0x4014000000000000 (mant = 5*2^50, exp2 = -50) -> at eBase = -52: 5 * 2^52 = 22517998136852480
-- Exact Cholesky factor L = [[2 * 2^26, 0], [1 * 2^26, 2 * 2^26]] = [[134217728, 0], [67108864, 134217728]]
def denseRawF64 : List (List UInt64) :=
  [[0x4010000000000000, 0x4000000000000000],
   [0x4000000000000000, 0x4014000000000000]]

def denseScaledA : List (List Int) :=
  [[18014398509481984, 9007199254740992],
   [9007199254740992, 22517998136852480]]

def denseFactorL : List (List Int) :=
  [[134217728, 0],
   [67108864, 134217728]]

theorem nontrivial_f64_dense_bridge_to_cholesky :
    ChainedCert
      (F64MatBridge 2 2 (-52) denseRawF64 denseScaledA)
      (CholeskySpdSpec 2 denseScaledA denseFactorL 1 0)
      denseScaledA denseScaledA :=
  chain_certs
    (f64MatBridge_sound 2 2 (-52) denseRawF64 denseScaledA rfl)
    rfl
    (cholesky_spd_sound 2 denseScaledA denseFactorL 1 0 rfl)

/-! ### 5. Rational-Domain (`ℚⁿ`) OLS & PAVA + Approximate `tol > 0` QP Suboptimality Bound -/

theorem ols_global_opt_rat_example :
    OlsGlobalOptRat 3 2 [[1, 0], [0, 1], [1, 1]] [1, 2, 3] [1, 2] :=
  ols_normal_eq_sound_rat 3 2 [[1, 0], [0, 1], [1, 1]] [1, 2, 3] [1, 2] rfl

theorem pava_global_opt_rat_example :
    PavaGlobalOptRat 3 [1, 1, 1] [4, 2, 6] [3, 3, 6] :=
  pava_global_opt_sound_rat 3 [1, 1, 1] [4, 2, 6] [3, 3, 6] rfl

-- Approximate QP with nonzero dual tolerance dTol2 = 1:
-- min x0^2 + x1^2 - 4 x0 - 2 x1 s.t. x0 + x1 = 2, 0 ≤ x ≤ 5; approx w = [1, 1], Q = [[2,0],[0,2]]
-- Use Q = [[1,0],[0,1]] = I Iᵀ, c = [-5, -1], w = [2, 0] with perturbed yEq = [2] (dTol2 = 1):
-- gradL = [2 - 5 + 2, 0 - 1 + 2] = [-1, 1] (within dTol2 = 1 of 0!)
theorem qp_approx_subopt_tol_gt_zero_example :
    ∀ w' : Nat → Int,
      (∀ i, i < 2 → 0 ≤ w' i ∧ w' i ≤ 2) →
      (∀ i, i < 2 → -2 ≤ w' i - vecGet [2, 0] i ∧ w' i - vecGet [2, 0] i ≤ 2) →
      rangeSum 2 (fun j => matGet [[1, 1]] 0 j * w' j) = 2 →
      quadObj2 2 [[1, 0], [0, 1]] [-5, -1] (vecGet [2, 0]) -
        quadObj2 2 [[1, 0], [0, 1]] [-5, -1] w' ≤ 8 := by
  intro w' hbox hdiam heq
  have hbd := qp_approx_subopt_bound 2 1 0
    [[1, 0], [0, 1]] [[1, 0], [0, 1]] [-5, -1] [0, 0] [2, 2] [2, 0]
    [[1, 1]] [2] [2] [] [] []
    0 1 0 2 2
    (by
      intro i j hi hj
      have h0 : i = 0 ∨ i = 1 := by omega
      have h1 : j = 0 ∨ j = 1 := by omega
      rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rfl)
    (qp_kkt_sound 2 1 0
      [[1, 0], [0, 1]] [-5, -1] [0, 0] [2, 2] [2, 0]
      [[1, 1]] [2] [2] [] [] [] 1 0 0 1 0 rfl)
    (by intro k hk; have hk0 : k = 0 := by omega
        rw [hk0]; unfold vecGet; simp)
    w'
    (by intro i hi; have h01 : i = 0 ∨ i = 1 := by omega
        rcases h01 with rfl | rfl <;> exact hbox _ hi)
    hdiam
    (by intro k hk; have hk0 : k = 0 := by omega
        rw [hk0]; exact heq)
    (by intro k hk; exact False.elim (Nat.not_lt_zero _ hk))
  omega

/-! ### 6. Exact Rational `LDLᵀ` PD on `[[2, 1], [1, 2]]` (No Integer `LLᵀ` Exists!) -/

-- A = [[2, 1], [1, 2]] has irrational √2 and √(3/2), so integer LLᵀ is impossible.
-- Exact rational LDLᵀ at scale = 2: L = [[2, 0], [1, 1]], D = [1, 3] => L D Lᵀ = [[4, 2], [2, 4]] = 2 * A!
theorem ldl_exact_pd_non_integer_sqrt :
    LdlExactPdSpec 2 [[2, 1], [1, 2]] [[2, 0], [1, 1]] [1, 3] 2 :=
  ldl_exact_pd_sound 2 [[2, 1], [1, 2]] [[2, 0], [1, 1]] [1, 3] 2 rfl

/-! ### 7. `n = 32` LP Global Optimality over `ℚ³²` + `n = 32` Shortest Path (Default Limits!) -/

def lp32C : List Int := (List.range 32).map (fun (j : Nat) => (j : Int) + 1)
def lp32AEq : List (List Int) := [List.replicate 32 1]
def lp32Lb : List Int := List.replicate 32 0
def lp32Ub : List Int := List.replicate 32 5
-- min ∑_{j=0}^{31} (j+1) x_j s.t. ∑ x_j = 12, 0 ≤ x_j ≤ 5 => x* = [5, 5, 2, 0, ..., 0], obj = 5 + 10 + 6 = 21.
-- Dual: yEq = [-3], zHi = [2, 1, 0, ..., 0], zLo = [0, 0, 0, 1, 2, ..., 29] => dualObj = 36 - 15 = 21!
def lp32X : List Int := [5, 5, 2] ++ List.replicate 29 0
def lp32ZLo : List Int := (List.range 32).map (fun (j : Nat) => if j < 3 then (0 : Int) else (j : Int) - 2)
def lp32ZHi : List Int := [2, 1] ++ List.replicate 30 0

theorem scale32_lp_global_opt_rat :
    LpGlobalOptRat 32 0 1 lp32C [] [] lp32AEq [12] lp32Lb lp32Ub lp32X :=
  lpOptCheck_sound_rat 32 0 1 lp32C [] [] lp32AEq [12] lp32Lb lp32Ub lp32X
    [] [-3] lp32ZLo lp32ZHi rfl

def sp32Edges : List WEdge :=
  ((List.range 31).map fun i => (i, i + 1, (2 : Int))) ++
  [(0, 8, 15), (8, 16, 15), (16, 24, 15), (24, 31, 13)]

def sp32Dist : List Int :=
  (List.range 32).map fun (i : Nat) =>
    if i < 8 then 2 * (i : Int)
    else if i < 16 then 15 + 2 * ((i : Int) - 8)
    else if i < 24 then 30 + 2 * ((i : Int) - 16)
    else if i < 31 then 45 + 2 * ((i : Int) - 24)
    else (58 : Int)

def sp32Walk : List WEdge := [(0, 8, 15), (8, 16, 15), (16, 24, 15), (24, 31, 13)]

theorem scale32_shortest_path :
    ShortestPathOptimal sp32Edges 0 31 sp32Walk :=
  shortestPath_sound sp32Edges 0 31 sp32Walk sp32Dist rfl

/-! ### 8. Hoisted `sid_zero_sound` on 4-Node Chain DAG (`0 -> 1 -> 2 -> 3`) -/

def chain4 : List (List Bool) :=
  [[false, true, false, false],
   [false, false, true, false],
   [false, false, false, true],
   [false, false, false, false]]

def chain4MutGs : List (List (List Bool)) :=
  (List.range 4).map fun i =>
    (List.range 4).map fun u =>
      (List.range 4).map fun v => if u = i then false else matBGet chain4 u v

def chain4Seeds : List (List Bool) :=
  (List.range 4).map fun i => (List.range 4).map fun u => u == i

def chain4Descs : List (List Bool) :=
  (List.range 4).map fun i => (List.range 4).map fun u => i ≤ u

-- In mutilated chain G_{\underline{i}}, conditioning on pa(i) = {i-1} blocks all backdoor paths!
-- So hcd[i] = {0..i-1} (for i>0), visUp[i] = {i-1} (for i>0), visDown[i] = ∅!
def chain4Hcds : List (List Bool) :=
  [[false, false, false, false],
   [true, false, false, false],
   [true, true, false, false],
   [true, true, true, false]]

def chain4VisUps : List (List Bool) :=
  [[false, false, false, false],
   [true, false, false, false],
   [false, true, false, false],
   [false, false, true, false]]

def chain4VisDowns : List (List Bool) := List.replicate 4 (List.replicate 4 false)

theorem scale_hoisted_sid_zero_fast :
    WorldFold.GraphCausal.SidZero 4 chain4 chain4 :=
  WorldFold.GraphCausal.sid_zero_sound 4 chain4 chain4 [0, 1, 2, 3] [0, 1, 2, 3]
    [0, 1, 2, 3] [0, 1, 2, 3] chain4MutGs chain4Seeds chain4Descs chain4Hcds chain4VisUps chain4VisDowns rfl

/-! ### 9. Structural-Traversal Doubling Benchmarks (`n → 2n`) for `Ieee754` & `BitExact` -/

def f64VecRaw (n : Nat) : List UInt64 := List.replicate n 0x3FF0000000000000
def f64VecScaled (n : Nat) : List Int := List.replicate n 4503599627370496

theorem scale16_f64_vec_bridge :
    F64VecBridge 16 (-52) (f64VecRaw 16) (f64VecScaled 16) :=
  f64VecBridge_sound 16 (-52) (f64VecRaw 16) (f64VecScaled 16) rfl

theorem scale32_f64_vec_bridge :
    F64VecBridge 32 (-52) (f64VecRaw 32) (f64VecScaled 32) :=
  f64VecBridge_sound 32 (-52) (f64VecRaw 32) (f64VecScaled 32) rfl

def f64MatRaw (n : Nat) : List (List UInt64) := List.replicate n (f64VecRaw n)
def f64MatScaled (n : Nat) : List (List Int) := List.replicate n (f64VecScaled n)

theorem scale8x8_f64_mat_bridge :
    F64MatBridge 8 8 (-52) (f64MatRaw 8) (f64MatScaled 8) :=
  f64MatBridge_sound 8 8 (-52) (f64MatRaw 8) (f64MatScaled 8) rfl

theorem scale16x16_f64_mat_bridge :
    F64MatBridge 16 16 (-52) (f64MatRaw 16) (f64MatScaled 16) :=
  f64MatBridge_sound 16 16 (-52) (f64MatRaw 16) (f64MatScaled 16) rfl

def disjointStarts (n : Nat) : List Nat := (List.range n).map (fun i => i * 64)
def disjointStops (n : Nat) : List Nat := (List.range n).map (fun i => (i + 1) * 64)

theorem scale16_intervals_disjoint :
    WorldFold.BitExact.IntervalsDisjoint 16 (disjointStarts 16) (disjointStops 16) (16 * 64) :=
  WorldFold.BitExact.intervalsDisjoint_sound 16 (disjointStarts 16) (disjointStops 16) (16 * 64) rfl

theorem scale32_intervals_disjoint :
    WorldFold.BitExact.IntervalsDisjoint 32 (disjointStarts 32) (disjointStops 32) (32 * 64) :=
  WorldFold.BitExact.intervalsDisjoint_sound 32 (disjointStarts 32) (disjointStops 32) (32 * 64) rfl

#print axioms scale16_cholesky_spd
#print axioms scale16_input_A_strictly_pd
#print axioms scale16_lp_global_opt_rat
#print axioms scale16_shortest_path
#print axioms nontrivial_f64_dense_bridge_to_cholesky
#print axioms ols_global_opt_rat_example
#print axioms pava_global_opt_rat_example
#print axioms qp_approx_subopt_tol_gt_zero_example
#print axioms ldl_exact_pd_non_integer_sqrt
#print axioms scale32_lp_global_opt_rat
#print axioms scale32_shortest_path
#print axioms scale_hoisted_sid_zero_fast
#print axioms scale16_f64_vec_bridge
#print axioms scale32_f64_vec_bridge
#print axioms scale8x8_f64_mat_bridge
#print axioms scale16x16_f64_mat_bridge
#print axioms scale16_intervals_disjoint
#print axioms scale32_intervals_disjoint

end Examples.ScaleBench
