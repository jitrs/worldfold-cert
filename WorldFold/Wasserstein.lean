import WorldFold.Basic
import WorldFold.OrderMono
import WorldFold.Assignment

/-!
  `WorldFold.Wasserstein` — Soundness theorems for 1D Wasserstein-1
  on equal-length sorted integer samples `(u, v)`:
  1. Kantorovich-Rubinstein Weak Duality (`wasserstein1d_kr_dual`):
     For any 1-Lipschitz potential `φ`, `∑ φ(u_i) - ∑ φ(v_i) ≤ ∑ |u_i - v_i|`.
  2. Comonotone Global Optimality over ALL `n!` Permutations (`wasserstein1d_comonotone_optimal`):
     When `u` and `v` are sorted non-decreasing, the identity coupling `(u_i, v_i)` achieves
     minimum `L1` transport cost over EVERY bijection `σ : 0..n-1 → 0..n-1`!
-/

namespace WorldFold.Wasserstein

open WorldFold.OrderMono
open WorldFold.Assignment

/-- `L1` transport cost under coupling `σ` for equal-length samples `(u, v)`. -/
def transportCost (n : Nat) (u v : List Int) (σ : Nat → Nat) : Int :=
  rangeSum n (fun i => absDiffInt (vecGet u i) (vecGet v (σ i)))

/-- 1-Lipschitz potential predicate over `Int`. -/
def IsOneLipschitz (φ : Int → Int) : Prop :=
  ∀ a b : Int, φ a - φ b ≤ absDiffInt a b

/-- Genuine 1D Wasserstein-1 Global Optimality & KR Weak Duality (`Prop`) for equal-length
    sorted samples `(u, v)` (`n = 0` degenerates to `0`):
    1. `u` and `v` are sorted non-decreasing;
    2. Comonotone coupling `i ↦ i` is globally optimal over ALL `n!` bijections `σ`;
    3. Every 1-Lipschitz potential `φ` satisfies `∑ φ(u_i) - ∑ φ(v_i) ≤ W1(u, v)`. -/
def Wasserstein1dOptimal (n : Nat) (u v : List Int) : Prop :=
  IsNonDecreasing n u ∧
  IsNonDecreasing n v ∧
  (∀ σ : Nat → Nat, IsValidMatching n n σ →
    transportCost n u v id ≤ transportCost n u v σ) ∧
  (∀ φ : Int → Int, IsOneLipschitz φ →
    rangeSum n (fun i => φ (vecGet u i)) - rangeSum n (fun i => φ (vecGet v i)) ≤
      transportCost n u v id)

/-- Executable checker for sorted equal-length 1D Wasserstein-1 samples `(u, v)`. -/
def wasserstein1dCheck (n : Nat) (u v : List Int) : Bool :=
  isNonDecreasingCheck n u && isNonDecreasingCheck n v

/-- Elementary monotonicity swap inequality for `|·|`:
    if `a ≤ a'` and `b ≤ b'`, then `|a - b| + |a' - b'| ≤ |a - b'| + |a' - b|`. -/
private theorem absDiffInt_swap_le {a a' b b' : Int} (ha : a ≤ a') (hb : b ≤ b') :
    absDiffInt a b + absDiffInt a' b' ≤ absDiffInt a b' + absDiffInt a' b := by
  unfold absDiffInt
  omega

/-- Kantorovich-Rubinstein weak duality for any 1-Lipschitz potential `φ`. -/
theorem wasserstein1d_kr_dual (n : Nat) (u v : List Int) (φ : Int → Int)
    (hlip : IsOneLipschitz φ) :
    rangeSum n (fun i => φ (vecGet u i)) - rangeSum n (fun i => φ (vecGet v i)) ≤
      transportCost n u v id := by
  unfold transportCost
  rw [← rangeSum_sub]
  apply rangeSum_le_rangeSum
  intro i _
  exact hlip (vecGet u i) (vecGet v i)

private theorem rangeSum_replace_one : ∀ (m k : Nat) (f g : Nat → Int),
    k < m →
    (∀ i, i < m → i ≠ k → f i = g i) →
    rangeSum m f - rangeSum m g = f k - g k
  | 0, _, _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | r + 1, k, f, g, hk, hsame => by
    simp only [rangeSum]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · have hkr : f r = g r := hsame r (Nat.lt_succ_self r) (Nat.ne_of_gt hlt)
      have hrec := rangeSum_replace_one r k f g hlt (fun i hi hne => hsame i (Nat.lt_succ_of_lt hi) hne)
      omega
    · subst heq
      have hrest : rangeSum k f = rangeSum k g :=
        rangeSum_congr k f g (fun i hi => hsame i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      omega

/-- Comonotone coupling `(u_i, v_i)` achieves global minimum `L1` transport cost over ALL `n!` permutations. -/
theorem wasserstein1d_comonotone_optimal : ∀ (n : Nat) (u v : List Int),
    IsNonDecreasing n u →
    IsNonDecreasing n v →
    ∀ σ : Nat → Nat, IsValidMatching n n σ →
      transportCost n u v id ≤ transportCost n u v σ
  | 0, _, _, _, _, _, _ => by
    unfold transportCost; simp only [rangeSum]; exact Int.le_refl 0
  | m + 1, u, v, hu, hv, σ, hσ => by
    rcases inj_fin_surj (m + 1) σ hσ m (Nat.lt_succ_self m) with ⟨k, hk, hsk⟩
    have hu_m : IsNonDecreasing m u :=
      ⟨Nat.le_of_succ_le hu.1, fun i j hij hj => hu.2 i j hij (Nat.lt_succ_of_lt hj)⟩
    have hv_m : IsNonDecreasing m v :=
      ⟨Nat.le_of_succ_le hv.1, fun i j hij hj => hv.2 i j hij (Nat.lt_succ_of_lt hj)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
    · -- k < m with σ k = m: swap σ k and σ m to form σ' fixing m
      let σ' : Nat → Nat := fun i => if i = k then σ m else σ i
      have hσ'_m : IsValidMatching m m σ' := by
        refine ⟨?_, ?_⟩
        · intro i hi
          dsimp only [σ']
          split
          · have hne : σ m ≠ m := fun hsm => by
              have := hσ.2 m k (Nat.lt_succ_self m) hk (hsm.trans hsk.symm); omega
            have hlt := hσ.1 m (Nat.lt_succ_self m); omega
          · rename_i hne
            have hval : σ i ≠ m := fun hsi =>
              hne (hσ.2 i k (Nat.lt_succ_of_lt hi) hk (hsi.trans hsk.symm))
            have hlt := hσ.1 i (Nat.lt_succ_of_lt hi); omega
        · intro i1 i2 h1 h2 heq
          dsimp only [σ'] at heq
          by_cases c1 : i1 = k <;> by_cases c2 : i2 = k
          · omega
          · simp only [c1, c2, ↓reduceIte] at heq
            have := hσ.2 m i2 (Nat.lt_succ_self m) (Nat.lt_succ_of_lt h2) heq; omega
          · simp only [c1, c2, ↓reduceIte] at heq
            have := hσ.2 i1 m (Nat.lt_succ_of_lt h1) (Nat.lt_succ_self m) heq; omega
          · simp only [c1, c2, ↓reduceIte] at heq
            exact hσ.2 i1 i2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) heq
      have hih := wasserstein1d_comonotone_optimal m u v hu_m hv_m σ' hσ'_m
      have hswap_diff := rangeSum_replace_one m k
        (fun i => absDiffInt (vecGet u i) (vecGet v (σ' i)))
        (fun i => absDiffInt (vecGet u i) (vecGet v (σ i)))
        hklt
        (fun i _ hne => by dsimp only [σ']; simp only [hne, ↓reduceIte])
      have hswap_k : σ' k = σ m := by dsimp only [σ']; simp only [↓reduceIte]
      have huk : vecGet u k ≤ vecGet u m := hu.2 k m (Nat.le_of_lt hklt) (Nat.lt_succ_self m)
      have hvm : vecGet v (σ m) ≤ vecGet v m :=
        hv.2 (σ m) m (Nat.lt_succ_iff.mp (hσ.1 m (Nat.lt_succ_self m))) (Nat.lt_succ_self m)
      have htri := absDiffInt_swap_le huk hvm
      unfold transportCost at hih ⊢
      simp only [rangeSum, id_eq] at hih ⊢
      rw [hswap_k, hsk] at hswap_diff
      omega
    · -- k = m, so σ already maps m ↦ m
      have hsm : σ m = m := by rw [hkeq] at hsk; exact hsk
      have hσ_m : IsValidMatching m m σ := by
        refine ⟨?_, fun i1 i2 h1 h2 heq =>
          hσ.2 i1 i2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) heq⟩
        intro i hi
        have hlt := hσ.1 i (Nat.lt_succ_of_lt hi)
        have hne : σ i ≠ m := fun hsi => by
          have := hσ.2 i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) (hsi.trans hsm.symm); omega
        omega
      have hih := wasserstein1d_comonotone_optimal m u v hu_m hv_m σ hσ_m
      unfold transportCost at hih ⊢
      simp only [rangeSum, id_eq, hsm] at hih ⊢
      omega

/-- Soundness Theorem:
    `wasserstein1dCheck = true → Wasserstein1dOptimal n u v`. -/
theorem wasserstein1d_sound (n : Nat) (u v : List Int)
    (h : wasserstein1dCheck n u v = true) :
    Wasserstein1dOptimal n u v := by
  unfold wasserstein1dCheck at h
  rw [Bool.and_eq_true] at h
  have hu := isNonDecreasing_sound n u h.1
  have hv := isNonDecreasing_sound n v h.2
  exact ⟨hu, hv, wasserstein1d_comonotone_optimal n u v hu hv, wasserstein1d_kr_dual n u v⟩

end WorldFold.Wasserstein
