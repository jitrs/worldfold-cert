import WorldFold.Basic
import WorldFold.OrderMono

/-!
  `WorldFold.Crps` — Soundness theorems for Empirical CRPS:
  1. `sorted_spread_eq_pairAbsSum`: for sorted non-decreasing `x`, the `O(m log m)` formula
     `2 ∑_{i < m} (2i + 1 - m) x_i` equals the exact `O(m²)` pairwise sum `∑_{i, j < m} |x_i - x_j|`.
  2. `crps_nonneg`: the scaled empirical CRPS `2 m ∑_i |x_i - y| - ∑_{i, j} |x_i - x_j|` is
     non-negative for ALL ensembles `x` and observations `y` (`m = 0` degenerates to `0`).
-/

namespace WorldFold.Crps

open WorldFold.OrderMono

/-- Exact `O(m²)` pairwise absolute difference sum `∑_{i < m} ∑_{j < m} |x_i - x_j|`. -/
def pairAbsSum (m : Nat) (x : List Int) : Int :=
  rangeSum m (fun i => rangeSum m (fun j => absDiffInt (vecGet x i) (vecGet x j)))

/-- Exact `O(m log m)` sorted spread formula `2 * ∑_{i < m} (2i + 1 - m) * x_i`. -/
def sortedSpreadSum (m : Nat) (x : List Int) : Int :=
  2 * rangeSum m (fun i => ((2 * i + 1 : Int) - (m : Int)) * vecGet x i)

/-- Scaled empirical CRPS `2 m ∑_{i < m} |x_i - y| - ∑_{i, j < m} |x_i - x_j|`. -/
def crpsScaled (m : Nat) (x : List Int) (y : Int) : Int :=
  2 * (m : Int) * rangeSum m (fun i => absDiffInt (vecGet x i) y) - pairAbsSum m x

/-- Genuine Empirical CRPS Specification (`Prop`):
    1. `x` is sorted non-decreasing;
    2. `sortedSpreadSum m x = pairAbsSum m x`;
    3. `0 ≤ crpsScaled m x y` (non-negativity of the scaled empirical CRPS). -/
def CrpsSpec (m : Nat) (x : List Int) (y : Int) : Prop :=
  IsNonDecreasing m x ∧
  sortedSpreadSum m x = pairAbsSum m x ∧
  0 ≤ crpsScaled m x y

/-- Executable checker for empirical CRPS on sorted ensemble `x`. -/
def crpsCheck (m : Nat) (x : List Int) : Bool :=
  isNonDecreasingCheck m x

private theorem absDiffInt_self (a : Int) : absDiffInt a a = 0 := by
  unfold absDiffInt; simp

private theorem absDiffInt_of_le {a b : Int} (h : a ≤ b) : absDiffInt a b = b - a := by
  unfold absDiffInt; omega

private theorem absDiffInt_of_ge {a b : Int} (h : b ≤ a) : absDiffInt a b = a - b := by
  unfold absDiffInt; omega

private theorem absDiffInt_triangle (a b y : Int) :
    absDiffInt a b ≤ absDiffInt a y + absDiffInt b y := by
  unfold absDiffInt; omega

/-- `O(m log m)` sorted spread formula equals exact `O(m²)` pairwise sum for non-decreasing `x`. -/
theorem sorted_spread_eq_pairAbsSum : ∀ (m : Nat) (x : List Int),
    IsNonDecreasing m x → sortedSpreadSum m x = pairAbsSum m x
  | 0, _, _ => by
    unfold sortedSpreadSum pairAbsSum; simp [rangeSum]
  | k + 1, x, hmono => by
    have hmono_k : IsNonDecreasing k x :=
      ⟨Nat.le_of_succ_le hmono.1, fun i j hij hj => hmono.2 i j hij (Nat.lt_succ_of_lt hj)⟩
    have hih := sorted_spread_eq_pairAbsSum k x hmono_k
    -- 1. Expand pairAbsSum (k + 1) x
    have hpair :
        pairAbsSum (k + 1) x =
        pairAbsSum k x + 2 * rangeSum k (fun i => vecGet x k - vecGet x i) := by
      unfold pairAbsSum
      simp only [rangeSum, absDiffInt_self, Int.add_zero]
      have hcol :
          rangeSum k (fun i => rangeSum k (fun j => absDiffInt (vecGet x i) (vecGet x j)) +
                               absDiffInt (vecGet x i) (vecGet x k)) =
          rangeSum k (fun i => rangeSum k (fun j => absDiffInt (vecGet x i) (vecGet x j))) +
          rangeSum k (fun i => vecGet x k - vecGet x i) := by
        rw [rangeSum_add]
        congr 1
        apply rangeSum_congr; intro i hi
        exact absDiffInt_of_le (hmono.2 i k (Nat.le_of_lt hi) (Nat.lt_succ_self k))
      have hrow :
          rangeSum k (fun j => absDiffInt (vecGet x k) (vecGet x j)) =
          rangeSum k (fun i => vecGet x k - vecGet x i) := by
        apply rangeSum_congr; intro j hj
        exact absDiffInt_of_ge (hmono.2 j k (Nat.le_of_lt hj) (Nat.lt_succ_self k))
      rw [hcol, hrow]
      omega
    -- 2. Expand sortedSpreadSum (k + 1) x
    have hsorted :
        sortedSpreadSum (k + 1) x =
        sortedSpreadSum k x + 2 * rangeSum k (fun i => vecGet x k - vecGet x i) := by
      unfold sortedSpreadSum
      simp only [rangeSum]
      have hshift :
          rangeSum k (fun i => ((2 * i + 1 : Int) - ((k + 1 : Nat) : Int)) * vecGet x i) =
          rangeSum k (fun i => ((2 * i + 1 : Int) - (k : Int)) * vecGet x i) -
          rangeSum k (fun i => vecGet x i) := by
        rw [← rangeSum_sub]
        apply rangeSum_congr; intro i _
        have hcoef : ((2 * i + 1 : Int) - ((k + 1 : Nat) : Int)) =
            ((2 * i + 1 : Int) - (k : Int)) - 1 := by omega
        rw [hcoef, Int.sub_mul, Int.one_mul]
      have hdiff_sum : rangeSum k (fun i => vecGet x k - vecGet x i) =
          (k : Int) * vecGet x k - rangeSum k (fun i => vecGet x i) := by
        rw [rangeSum_sub, rangeSum_const]
      have hlast : ((2 * k + 1 : Int) - ((k + 1 : Nat) : Int)) * vecGet x k = (k : Int) * vecGet x k := by
        congr 1; omega
      rw [hshift, hlast, hdiff_sum]
      omega
    rw [hsorted, hih, hpair]

/-- Empirical CRPS is always non-negative for any ensemble `x` and observation `y`. -/
theorem crps_nonneg (m : Nat) (x : List Int) (y : Int) :
    0 ≤ crpsScaled m x y := by
  unfold crpsScaled pairAbsSum
  have hle :
      rangeSum m (fun i => rangeSum m (fun j => absDiffInt (vecGet x i) (vecGet x j))) ≤
      rangeSum m (fun i => rangeSum m (fun j => absDiffInt (vecGet x i) y + absDiffInt (vecGet x j) y)) := by
    apply rangeSum_le_rangeSum; intro i _
    apply rangeSum_le_rangeSum; intro j _
    exact absDiffInt_triangle (vecGet x i) (vecGet x j) y
  have hrhs :
      rangeSum m (fun i => rangeSum m (fun j => absDiffInt (vecGet x i) y + absDiffInt (vecGet x j) y)) =
      2 * (m : Int) * rangeSum m (fun i => absDiffInt (vecGet x i) y) := by
    have hsplit :
        rangeSum m (fun i => rangeSum m (fun j => absDiffInt (vecGet x i) y + absDiffInt (vecGet x j) y)) =
        rangeSum m (fun i => rangeSum m (fun _ => absDiffInt (vecGet x i) y)) +
        rangeSum m (fun _ => rangeSum m (fun j => absDiffInt (vecGet x j) y)) := by
      rw [← rangeSum_add]
      apply rangeSum_congr; intro i _
      rw [rangeSum_add]
    rw [hsplit, rangeSum_const]
    have h1 : rangeSum m (fun i => rangeSum m (fun _ => absDiffInt (vecGet x i) y)) =
        (m : Int) * rangeSum m (fun i => absDiffInt (vecGet x i) y) := by
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro i _
      exact rangeSum_const m _
    rw [h1, Int.mul_assoc 2 (m : Int)]
    omega
  rw [hrhs] at hle
  omega

/-- Soundness Theorem for Empirical CRPS. -/
theorem crps_sound (m : Nat) (x : List Int) (y : Int)
    (h : crpsCheck m x = true) :
    CrpsSpec m x y := by
  have hmono := isNonDecreasing_sound m x h
  exact ⟨hmono, sorted_spread_eq_pairAbsSum m x hmono, crps_nonneg m x y⟩

end WorldFold.Crps
