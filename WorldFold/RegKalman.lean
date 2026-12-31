import WorldFold.Basic

/-!
  `WorldFold.RegKalman` — Soundness theorems for:
  1. OLS Normal Equations → Pythagorean Decomposition & Global Optimality (`ols_normal_eq_sound`, `ols_normal_eq_sound_rat`).
  2. Ridge Regression → Strict Unique Global Optimality (`ridge_normal_eq_sound`, `ridge_normal_eq_sound_rat`).
  3. Kalman Filter Joseph-Form Covariance Update → Algebraic PSD Preservation (`kalman_joseph_psd_sound`)
     and End-to-End Linked Update (`kalman_joseph_full_sound`: `A = scale·I - K H`, `P = Lp Lpᵀ`, `R = Lr Lrᵀ`, symmetry + PSD).
-/

namespace WorldFold.RegKalman

/-! ### 1. OLS Pythagorean Global Optimality -/

/-- Matrix-vector product `(X β)_i = ∑_{j < n} X[i, j] * β_j`. -/
def matVec (n : Nat) (X : List (List Int)) (β : Nat → Int) (i : Nat) : Int :=
  rangeSum n (fun j => matGet X i j * β j)

/-- Residual sum of squares `‖X β - y‖₂²`. -/
def rss (m n : Nat) (X : List (List Int)) (y : List Int) (β : Nat → Int) : Int :=
  rangeSum m (fun i =>
    let r := matVec n X β i - vecGet y i
    r * r)

private theorem vecGet_map_range (m : Nat) (f : Nat → Int) (i : Nat) (hi : i < m) :
    vecGet ((List.range m).map f) i = f i := by
  unfold vecGet
  simp [List.getD_eq_getElem?_getD, hi]

private theorem matGet_map_range (r c : Nat) (f : Nat → Nat → Int) (i j : Nat)
    (hi : i < r) (hj : j < c) :
    matGet ((List.range r).map (fun row => (List.range c).map (fun col => f row col))) i j = f i j := by
  unfold matGet
  simp [List.getD_eq_getElem?_getD, hi, hj]

/-- Executable checker for exact OLS normal equations `Xᵀ (X β̂ - y) = 0` with exact input shape
    checks (rejects silent zero-padding), hoisting `r = X β̂ - y` once before the feature loop
    (structural traversal complexity `O(m²n + mn²)` due to column-wise `matGet X i j`). -/
def olsNormalEqCheck (m n : Nat) (X : List (List Int)) (y βHat : List Int) : Bool :=
  matShapeCheck X m n &&
  vecShapeCheck y m &&
  vecShapeCheck βHat n &&
  let res := (List.range m).map (fun i => dotPrefix n (X.getD i []) βHat - vecGet y i)
  rangeAll n (fun j =>
    decide (rangeSum m (fun i => matGet X i j * vecGet res i) = 0))

/-- Genuine OLS Global Optimality (`Prop`): `∀ β, rss(β̂) ≤ rss(β)` with exact Pythagorean identity. -/
def OlsGlobalOpt (m n : Nat) (X : List (List Int)) (y βHat : List Int) : Prop :=
  ∀ β : Nat → Int,
    rss m n X y β =
      rss m n X y (vecGet βHat) +
      rangeSum m (fun i =>
        let d := matVec n X (fun j => β j - vecGet βHat j) i
        d * d) ∧
    rss m n X y (vecGet βHat) ≤ rss m n X y β

private theorem rss_pythagorean_expand (m n : Nat) (X : List (List Int)) (y βHat : List Int) (β : Nat → Int) :
    rss m n X y β =
      rss m n X y (vecGet βHat) +
      rangeSum m (fun i =>
        let d := matVec n X (fun j => β j - vecGet βHat j) i
        d * d) +
      2 * rangeSum n (fun j =>
        (β j - vecGet βHat j) *
        rangeSum m (fun i => matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i))) := by
  unfold rss
  have hrow : ∀ i,
      (matVec n X β i - vecGet y i) * (matVec n X β i - vecGet y i) =
      (matVec n X (vecGet βHat) i - vecGet y i) * (matVec n X (vecGet βHat) i - vecGet y i) +
      matVec n X (fun j => β j - vecGet βHat j) i * matVec n X (fun j => β j - vecGet βHat j) i +
      2 * (matVec n X (fun j => β j - vecGet βHat j) i * (matVec n X (vecGet βHat) i - vecGet y i)) := by
    intro i
    have hdiff : matVec n X β i - vecGet y i =
        (matVec n X (vecGet βHat) i - vecGet y i) + matVec n X (fun j => β j - vecGet βHat j) i := by
      unfold matVec
      have hsub : rangeSum n (fun j => matGet X i j * (β j - vecGet βHat j)) =
          rangeSum n (fun j => matGet X i j * β j) -
          rangeSum n (fun j => matGet X i j * vecGet βHat j) := by
        rw [← rangeSum_sub]
        apply rangeSum_congr; intro j _
        rw [Int.mul_sub]
      dsimp only
      omega
    rw [hdiff, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_comm (matVec n X (vecGet βHat) i - vecGet y i) (matVec n X (fun j => β j - vecGet βHat j) i)]
    omega
  have hsum :
      rangeSum m (fun i => (matVec n X β i - vecGet y i) * (matVec n X β i - vecGet y i)) =
      rangeSum m (fun i => (matVec n X (vecGet βHat) i - vecGet y i) * (matVec n X (vecGet βHat) i - vecGet y i)) +
      rangeSum m (fun i => matVec n X (fun j => β j - vecGet βHat j) i * matVec n X (fun j => β j - vecGet βHat j) i) +
      2 * rangeSum m (fun i => matVec n X (fun j => β j - vecGet βHat j) i * (matVec n X (vecGet βHat) i - vecGet y i)) := by
    rw [← rangeSum_mul_left, ← rangeSum_add, ← rangeSum_add]
    apply rangeSum_congr; intro i _
    exact hrow i
  have hcross :
      rangeSum m (fun i => matVec n X (fun j => β j - vecGet βHat j) i * (matVec n X (vecGet βHat) i - vecGet y i)) =
      rangeSum n (fun j =>
        (β j - vecGet βHat j) *
        rangeSum m (fun i => matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i))) := by
    have h1 :
        rangeSum m (fun i => matVec n X (fun j => β j - vecGet βHat j) i * (matVec n X (vecGet βHat) i - vecGet y i)) =
        rangeSum m (fun i => rangeSum n (fun j =>
          (β j - vecGet βHat j) * (matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i)))) := by
      apply rangeSum_congr; intro i _
      unfold matVec
      rw [← rangeSum_mul_right]
      apply rangeSum_congr; intro j _
      calc
        matGet X i j * (β j - vecGet βHat j) * (matVec n X (vecGet βHat) i - vecGet y i)
            = (β j - vecGet βHat j) * matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i) := by
                rw [Int.mul_comm (matGet X i j)]
        _ = (β j - vecGet βHat j) * (matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i)) :=
              Int.mul_assoc _ _ _
    rw [h1, rangeSum_swap m n]
    apply rangeSum_congr; intro j _
    rw [rangeSum_mul_left]
  dsimp only
  rw [hsum, hcross]

/-- Soundness Theorem for OLS Pythagorean Global Optimality. -/
theorem ols_normal_eq_sound (m n : Nat) (X : List (List Int)) (y βHat : List Int)
    (h : olsNormalEqCheck m n X y βHat = true) :
    OlsGlobalOpt m n X y βHat := by
  intro β
  have hexp := rss_pythagorean_expand m n X y βHat β
  have hzero :
      rangeSum n (fun j =>
        (β j - vecGet βHat j) *
        rangeSum m (fun i => matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i))) = 0 := by
    apply rangeSum_zero; intro j hj
    have hj0 : rangeSum m (fun i => matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i)) = 0 := by
      unfold olsNormalEqCheck at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      have h0 := of_decide_eq_true (rangeAll_sound n _ h.2 j hj)
      rw [← h0]
      apply rangeSum_congr; intro i hi
      rw [vecGet_map_range m _ i hi, dotPrefix_eq_rangeSum]
      rfl
    rw [hj0, Int.mul_zero]
  rw [hzero, Int.mul_zero, Int.add_zero] at hexp
  have hnn : 0 ≤ rangeSum m (fun i =>
      let d := matVec n X (fun j => β j - vecGet βHat j) i
      d * d) := by
    apply rangeSum_nonneg; intro i _
    exact int_sq_nonneg _
  exact ⟨hexp, by omega⟩

/-- Scaled residual sum of squares for rational coefficient vector `β = u / D ∈ ℚⁿ`:
    `rssRat(D, u) = ∑_i ((X u)_i - D · y_i)² = D² · ‖X(u/D) - y‖₂²`. -/
def rssRat (m n : Nat) (X : List (List Int)) (y : List Int) (D : Int) (u : Nat → Int) : Int :=
  rangeSum m (fun i =>
    let r := matVec n X u i - D * vecGet y i
    r * r)

/-- Rational-domain (`ℚⁿ`) OLS Global Optimality: `∀ D > 0, ∀ u, D² · rss(β̂) ≤ rssRat(D, u)`
    (candidate `βHat : List Int` lies on the integer lattice; fractional optima require pre-scaling). -/
def OlsGlobalOptRat (m n : Nat) (X : List (List Int)) (y βHat : List Int) : Prop :=
  ∀ (D : Int) (u : Nat → Int), 0 < D →
    D * D * rss m n X y (vecGet βHat) ≤ rssRat m n X y D u

/-- Soundness Theorem: OLS optimality extends to ALL rational `u / D ∈ ℚⁿ`. -/
theorem ols_normal_eq_sound_rat (m n : Nat) (X : List (List Int)) (y βHat : List Int)
    (h : olsNormalEqCheck m n X y βHat = true) :
    OlsGlobalOptRat m n X y βHat := by
  intro D u _
  have hmatVecD : ∀ i,
      matVec n X (vecGet (βHat.map (fun v => D * v))) i = D * matVec n X (vecGet βHat) i := by
    intro i
    unfold matVec
    rw [← rangeSum_mul_left]
    apply rangeSum_congr; intro j _
    rw [vecGet_map_mul, Int.mul_left_comm]
  have hexp := rss_pythagorean_expand m n X (y.map (fun v => D * v)) (βHat.map (fun v => D * v)) u
  have hzero :
      rangeSum n (fun j =>
        (u j - vecGet (βHat.map (fun v => D * v)) j) *
        rangeSum m (fun i => matGet X i j *
          (matVec n X (vecGet (βHat.map (fun v => D * v))) i - vecGet (y.map (fun v => D * v)) i))) = 0 := by
    apply rangeSum_zero; intro j hj
    have hj0 : rangeSum m (fun i => matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i)) = 0 := by
      unfold olsNormalEqCheck at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      have h0 := of_decide_eq_true (rangeAll_sound n _ h.2 j hj)
      rw [← h0]
      apply rangeSum_congr; intro i hi
      rw [vecGet_map_range m _ i hi, dotPrefix_eq_rangeSum]
      rfl
    have hinner :
        rangeSum m (fun i => matGet X i j *
          (matVec n X (vecGet (βHat.map (fun v => D * v))) i - vecGet (y.map (fun v => D * v)) i)) =
        D * rangeSum m (fun i => matGet X i j * (matVec n X (vecGet βHat) i - vecGet y i)) := by
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro i _
      rw [hmatVecD, vecGet_map_mul, ← Int.mul_sub, Int.mul_left_comm]
    rw [hinner, hj0, Int.mul_zero, Int.mul_zero]
  have hrss_lhs : rss m n X (y.map (fun v => D * v)) u = rssRat m n X y D u := by
    unfold rss rssRat
    apply rangeSum_congr; intro i _
    rw [vecGet_map_mul]
  have hrss_base :
      rss m n X (y.map (fun v => D * v)) (vecGet (βHat.map (fun v => D * v))) =
      D * D * rss m n X y (vecGet βHat) := by
    unfold rss
    rw [← rangeSum_mul_left]
    apply rangeSum_congr; intro i _
    rw [hmatVecD, vecGet_map_mul, ← Int.mul_sub]
    calc
      D * (matVec n X (vecGet βHat) i - vecGet y i) *
        (D * (matVec n X (vecGet βHat) i - vecGet y i))
          = D * ((matVec n X (vecGet βHat) i - vecGet y i) *
              (D * (matVec n X (vecGet βHat) i - vecGet y i))) := Int.mul_assoc _ _ _
      _ = D * (D * ((matVec n X (vecGet βHat) i - vecGet y i) *
              (matVec n X (vecGet βHat) i - vecGet y i))) := by
            rw [Int.mul_left_comm (matVec n X (vecGet βHat) i - vecGet y i) D]
      _ = D * D * ((matVec n X (vecGet βHat) i - vecGet y i) *
              (matVec n X (vecGet βHat) i - vecGet y i)) := (Int.mul_assoc _ _ _).symm
  have hnn : 0 ≤ rangeSum m (fun i =>
      let d := matVec n X (fun j => u j - vecGet (βHat.map (fun v => D * v)) j) i
      d * d) := rangeSum_nonneg m _ (fun _ _ => int_sq_nonneg _)
  rw [hrss_lhs, hrss_base, hzero, Int.mul_zero, Int.add_zero] at hexp
  omega

/-! ### 2. Ridge Regression Strict Unique Global Optimality -/

/-- Ridge objective `‖X w - y‖₂² + lam · ‖w‖₂²`. -/
def ridgeObj (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (w : Nat → Int) : Int :=
  rss m n X y w + lam * rangeSum n (fun j => w j * w j)

/-- Executable checker for exact Ridge normal equations `Xᵀ(X ŵ - y) + lam · ŵ = 0` with `lam > 0`
    and exact input shape checks (structural traversal complexity `O(m²n + mn²)`). -/
def ridgeNormalEqCheck (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int) : Bool :=
  matShapeCheck X m n &&
  vecShapeCheck y m &&
  vecShapeCheck wHat n &&
  decide (0 < lam) &&
  let res := (List.range m).map (fun i => dotPrefix n (X.getD i []) wHat - vecGet y i)
  rangeAll n (fun j =>
    decide (rangeSum m (fun i => matGet X i j * vecGet res i) + lam * vecGet wHat j = 0))

/-- Genuine Ridge Strict Unique Global Optimality (`Prop`):
    `∀ w, ridgeObj(ŵ) ≤ ridgeObj(w)`, and strictly `<` whenever `w ≠ ŵ` on `[0, n)`. -/
def RidgeUniqueOpt (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int) : Prop :=
  ∀ w : Nat → Int,
    ridgeObj m n X y lam (vecGet wHat) ≤ ridgeObj m n X y lam w ∧
    ((∃ j, j < n ∧ w j ≠ vecGet wHat j) →
      ridgeObj m n X y lam (vecGet wHat) < ridgeObj m n X y lam w)

/-- Soundness Theorem for Ridge Strict Unique Global Optimality. -/
theorem ridge_normal_eq_sound (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int)
    (h : ridgeNormalEqCheck m n X y lam wHat = true) :
    RidgeUniqueOpt m n X y lam wHat := by
  unfold ridgeNormalEqCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hlam : 0 < lam := of_decide_eq_true h.1.2
  have hne : ∀ j, j < n →
      rangeSum m (fun i => matGet X i j * (matVec n X (vecGet wHat) i - vecGet y i)) +
      lam * vecGet wHat j = 0 := by
    intro j hj
    have h0 := of_decide_eq_true (rangeAll_sound n _ h.2 j hj)
    rw [← h0]
    congr 1
    apply rangeSum_congr; intro i hi
    rw [vecGet_map_range m _ i hi, dotPrefix_eq_rangeSum]
    rfl
  intro w
  have hexp := rss_pythagorean_expand m n X y wHat w
  have hreg :
      rangeSum n (fun j => w j * w j) =
      rangeSum n (fun j => vecGet wHat j * vecGet wHat j) +
      rangeSum n (fun j => (w j - vecGet wHat j) * (w j - vecGet wHat j)) +
      2 * rangeSum n (fun j => (w j - vecGet wHat j) * vecGet wHat j) := by
    rw [← rangeSum_mul_left, ← rangeSum_add, ← rangeSum_add]
    apply rangeSum_congr; intro j _
    have hsplit : w j = vecGet wHat j + (w j - vecGet wHat j) := by omega
    conv => lhs; rw [hsplit]
    rw [Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_comm (vecGet wHat j) (w j - vecGet wHat j)]
    omega
  have hcross_zero :
      rangeSum n (fun j =>
        (w j - vecGet wHat j) *
        rangeSum m (fun i => matGet X i j * (matVec n X (vecGet wHat) i - vecGet y i))) +
      lam * rangeSum n (fun j => (w j - vecGet wHat j) * vecGet wHat j) = 0 := by
    rw [← rangeSum_mul_left, ← rangeSum_add]
    apply rangeSum_zero; intro j hj
    have hj0 := hne j hj
    have hfactor :
        (w j - vecGet wHat j) *
          rangeSum m (fun i => matGet X i j * (matVec n X (vecGet wHat) i - vecGet y i)) +
        lam * ((w j - vecGet wHat j) * vecGet wHat j) =
        (w j - vecGet wHat j) *
          (rangeSum m (fun i => matGet X i j * (matVec n X (vecGet wHat) i - vecGet y i)) +
           lam * vecGet wHat j) := by
      rw [Int.mul_add]
      congr 1
      calc
        lam * ((w j - vecGet wHat j) * vecGet wHat j)
            = (lam * (w j - vecGet wHat j)) * vecGet wHat j := (Int.mul_assoc _ _ _).symm
        _ = ((w j - vecGet wHat j) * lam) * vecGet wHat j := by rw [Int.mul_comm lam]
        _ = (w j - vecGet wHat j) * (lam * vecGet wHat j) := Int.mul_assoc _ _ _
    rw [hfactor, hj0, Int.mul_zero]
  have hobj_eq :
      ridgeObj m n X y lam w =
      ridgeObj m n X y lam (vecGet wHat) +
      rangeSum m (fun i =>
        let d := matVec n X (fun j => w j - vecGet wHat j) i
        d * d) +
      lam * rangeSum n (fun j => (w j - vecGet wHat j) * (w j - vecGet wHat j)) := by
    unfold ridgeObj
    rw [hexp, hreg, Int.mul_add, Int.mul_add]
    have h2 :
        2 * rangeSum n (fun j =>
          (w j - vecGet wHat j) *
          rangeSum m (fun i => matGet X i j * (matVec n X (vecGet wHat) i - vecGet y i))) +
        lam * (2 * rangeSum n (fun j => (w j - vecGet wHat j) * vecGet wHat j)) = 0 := by
      have hl2 : lam * (2 * rangeSum n (fun j => (w j - vecGet wHat j) * vecGet wHat j)) =
          2 * (lam * rangeSum n (fun j => (w j - vecGet wHat j) * vecGet wHat j)) := by
        rw [← Int.mul_assoc, Int.mul_comm lam 2, Int.mul_assoc]
      rw [hl2, ← Int.mul_add, hcross_zero, Int.mul_zero]
    omega
  have hd1 : 0 ≤ rangeSum m (fun i =>
      let d := matVec n X (fun j => w j - vecGet wHat j) i
      d * d) := rangeSum_nonneg m _ (fun _ _ => int_sq_nonneg _)
  have hd2 : 0 ≤ rangeSum n (fun j => (w j - vecGet wHat j) * (w j - vecGet wHat j)) :=
    rangeSum_nonneg n _ (fun _ _ => int_sq_nonneg _)
  have hterm2 : 0 ≤ lam * rangeSum n (fun j => (w j - vecGet wHat j) * (w j - vecGet wHat j)) :=
    Int.mul_nonneg (Int.le_of_lt hlam) hd2
  refine ⟨by omega, ?_⟩
  intro ⟨j, hj, hjne⟩
  have hpos2 : 0 < rangeSum n (fun k => (w k - vecGet wHat k) * (w k - vecGet wHat k)) :=
    rangeSum_pos_of_nonneg_and_exists_pos n _ (fun _ _ => int_sq_nonneg _)
      ⟨j, hj, int_sq_pos_of_ne_zero (by omega)⟩
  have hlam_pos2 : 0 < lam * rangeSum n (fun k => (w k - vecGet wHat k) * (w k - vecGet wHat k)) :=
    Int.mul_pos hlam hpos2
  omega

/-- Scaled Ridge objective for rational coefficient vector `w = u / D ∈ ℚⁿ`:
    `ridgeObjRat(D, u) = rssRat(D, u) + lam · ∑_j u_j² = D² · (‖X(u/D) - y‖₂² + lam · ‖u/D‖₂²)`. -/
def ridgeObjRat (m n : Nat) (X : List (List Int)) (y : List Int) (lam D : Int) (u : Nat → Int) : Int :=
  rssRat m n X y D u + lam * rangeSum n (fun j => u j * u j)

/-- Rational-domain (`ℚⁿ`) Ridge Strict Unique Global Optimality over ALL rational `u / D ∈ ℚⁿ`. -/
def RidgeUniqueOptRat (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int) : Prop :=
  ∀ (D : Int) (u : Nat → Int), 0 < D →
    D * D * ridgeObj m n X y lam (vecGet wHat) ≤ ridgeObjRat m n X y lam D u ∧
    ((∃ j, j < n ∧ u j ≠ D * vecGet wHat j) →
      D * D * ridgeObj m n X y lam (vecGet wHat) < ridgeObjRat m n X y lam D u)

/-- Soundness Theorem: Ridge strict unique optimality extends to `ℚⁿ`. -/
theorem ridge_normal_eq_sound_rat (m n : Nat) (X : List (List Int)) (y : List Int) (lam : Int) (wHat : List Int)
    (h : ridgeNormalEqCheck m n X y lam wHat = true) :
    RidgeUniqueOptRat m n X y lam wHat := by
  intro D u hD
  have hscaled : ridgeNormalEqCheck m n X (y.map (fun v => D * v)) lam (wHat.map (fun v => D * v)) = true := by
    unfold ridgeNormalEqCheck at h ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨h.1.1.1.1, ?_⟩, ?_⟩, h.1.2⟩, ?_⟩
    · unfold vecShapeCheck at h ⊢; simp [of_decide_eq_true h.1.1.1.2]
    · unfold vecShapeCheck at h ⊢; simp [of_decide_eq_true h.1.1.2]
    · have hall : ∀ j, j < n →
          rangeSum m (fun i => matGet X i j *
            vecGet ((List.range m).map (fun i => dotPrefix n (X.getD i []) (wHat.map (fun v => D * v)) -
              vecGet (y.map (fun v => D * v)) i)) i) +
          lam * vecGet (wHat.map (fun v => D * v)) j = 0 := by
        intro j hj
        have h0 := of_decide_eq_true (rangeAll_sound n _ h.2 j hj)
        have hsum :
            rangeSum m (fun i => matGet X i j *
              vecGet ((List.range m).map (fun i => dotPrefix n (X.getD i []) (wHat.map (fun v => D * v)) -
                vecGet (y.map (fun v => D * v)) i)) i) =
            D * rangeSum m (fun i => matGet X i j *
              vecGet ((List.range m).map (fun i => dotPrefix n (X.getD i []) wHat - vecGet y i)) i) := by
          rw [← rangeSum_mul_left]
          apply rangeSum_congr; intro i hi
          rw [vecGet_map_range m _ i hi, vecGet_map_range m _ i hi,
              dotPrefix_eq_rangeSum, dotPrefix_eq_rangeSum, vecGet_map_mul]
          have hdot : rangeSum n (fun k => vecGet (X.getD i []) k * vecGet (wHat.map (fun v => D * v)) k) =
              D * rangeSum n (fun k => vecGet (X.getD i []) k * vecGet wHat k) := by
            rw [← rangeSum_mul_left]
            apply rangeSum_congr; intro k _
            rw [vecGet_map_mul, Int.mul_left_comm]
          rw [hdot, ← Int.mul_sub, Int.mul_left_comm]
        rw [hsum, vecGet_map_mul, Int.mul_left_comm lam D, ← Int.mul_add, h0, Int.mul_zero]
      have hr : ∀ k, k ≤ n →
          rangeAll k (fun j => decide (
            rangeSum m (fun i => matGet X i j *
              vecGet ((List.range m).map (fun i => dotPrefix n (X.getD i []) (wHat.map (fun v => D * v)) -
                vecGet (y.map (fun v => D * v)) i)) i) +
            lam * vecGet (wHat.map (fun v => D * v)) j = 0)) = true := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ r ih =>
          intro hrle
          unfold rangeAll
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hall r (by omega)), ih (by omega)⟩
      exact hr n (Nat.le_refl n)
  have hopt := ridge_normal_eq_sound m n X (y.map (fun v => D * v)) lam (wHat.map (fun v => D * v)) hscaled u
  have hobj_u : ridgeObj m n X (y.map (fun v => D * v)) lam u = ridgeObjRat m n X y lam D u := by
    unfold ridgeObj ridgeObjRat rss rssRat
    congr 1; apply rangeSum_congr; intro i _; rw [vecGet_map_mul]
  have hobj_base :
      ridgeObj m n X (y.map (fun v => D * v)) lam (vecGet (wHat.map (fun v => D * v))) =
      D * D * ridgeObj m n X y lam (vecGet wHat) := by
    unfold ridgeObj rss
    rw [Int.mul_add]
    congr 1
    · rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro i _
      have hmv : matVec n X (vecGet (wHat.map (fun v => D * v))) i = D * matVec n X (vecGet wHat) i := by
        unfold matVec; rw [← rangeSum_mul_left]
        apply rangeSum_congr; intro j _; rw [vecGet_map_mul, Int.mul_left_comm]
      rw [hmv, vecGet_map_mul, ← Int.mul_sub]
      calc
        D * (matVec n X (vecGet wHat) i - vecGet y i) * (D * (matVec n X (vecGet wHat) i - vecGet y i))
            = D * ((matVec n X (vecGet wHat) i - vecGet y i) * (D * (matVec n X (vecGet wHat) i - vecGet y i))) :=
                Int.mul_assoc _ _ _
        _ = D * (D * ((matVec n X (vecGet wHat) i - vecGet y i) * (matVec n X (vecGet wHat) i - vecGet y i))) := by
              rw [Int.mul_left_comm (matVec n X (vecGet wHat) i - vecGet y i) D]
        _ = D * D * ((matVec n X (vecGet wHat) i - vecGet y i) * (matVec n X (vecGet wHat) i - vecGet y i)) :=
              (Int.mul_assoc _ _ _).symm
    · rw [Int.mul_left_comm (D * D) lam]
      congr 1
      rw [← rangeSum_mul_left]
      apply rangeSum_congr; intro j _
      rw [vecGet_map_mul]
      calc
        D * vecGet wHat j * (D * vecGet wHat j)
            = D * (vecGet wHat j * (D * vecGet wHat j)) := Int.mul_assoc _ _ _
        _ = D * (D * (vecGet wHat j * vecGet wHat j)) := by rw [Int.mul_left_comm (vecGet wHat j) D]
        _ = D * D * (vecGet wHat j * vecGet wHat j) := (Int.mul_assoc _ _ _).symm
  rw [hobj_u, hobj_base] at hopt
  refine ⟨hopt.1, fun ⟨j, hj, hne⟩ => hopt.2 ⟨j, hj, by rw [vecGet_map_mul]; exact hne⟩⟩

/-! ### 3. Kalman Filter Joseph-Form Covariance PSD Preservation -/

/-- Matrix product entry `(A B)[i, p] = ∑_{r < k} A[i, r] * B[r, p]`. -/
def matMulEntry (k : Nat) (A B : List (List Int)) (i p : Nat) : Int :=
  rangeSum k (fun r => matGet A i r * matGet B r p)

/-- Dual-factor Gram-sum covariance entry `((A Lp)(A Lp)ᵀ + (K Lr)(K Lr)ᵀ)[i, j]`
    (for full Kalman Joseph linkage `A = scale·I - K H`, `P = Lp Lpᵀ`, `R = Lr Lrᵀ`, see `KalmanJosephFullSpec`). -/
def josephEntry (n m : Nat) (A Lp K Lr : List (List Int)) (i j : Nat) : Int :=
  rangeSum n (fun p => matMulEntry n A Lp i p * matMulEntry n A Lp j p) +
  rangeSum m (fun q => matMulEntry m K Lr i q * matMulEntry m K Lr j q)

/-- Quadratic form `vᵀ M v` for an `n × n` matrix `M`. -/
abbrev quadFormMat (n : Nat) (M : List (List Int)) (v : Nat → Int) : Int :=
  quadForm n M v

/-- Genuine PSD property of updated covariance `Pnew`: `∀ v, vᵀ Pnew v ≥ 0`. -/
def IsPsdMat (n : Nat) (Pnew : List (List Int)) : Prop :=
  ∀ v : Nat → Int, 0 ≤ quadFormMat n Pnew v

/-- Executable `O(n³ + n²m + nm² + m³)` checker verifying exact input shapes and dual-factor
    Gram-sum identity `Pnew = (A Lp)(A Lp)ᵀ + (K Lr)(K Lr)ᵀ` via column-transposed `Lp`/`Lr`
    and `dotPrefix` in both Phase 1 (`M1 = A * Lp`, `M2 = K * Lr`) and Phase 2. -/
def kalmanJosephCheck (n m : Nat) (A Lp K Lr Pnew : List (List Int)) : Bool :=
  matShapeCheck A n n &&
  matShapeCheck Lp n n &&
  matShapeCheck K n m &&
  matShapeCheck Lr m m &&
  matShapeCheck Pnew n n &&
  let LpT := transposeIntMat n n Lp
  let LrT := transposeIntMat m m Lr
  let m1 := (List.range n).map (fun i =>
    let rowA := A.getD i []
    (List.range n).map (fun p => dotPrefix n rowA (LpT.getD p [])))
  let m2 := (List.range n).map (fun i =>
    let rowK := K.getD i []
    (List.range m).map (fun q => dotPrefix m rowK (LrT.getD q [])))
  rangeAll n (fun i =>
    let r1i := m1.getD i []
    let r2i := m2.getD i []
    let rowPnew := Pnew.getD i []
    rangeAll n (fun j =>
      decide (vecGet rowPnew j = dotPrefix n r1i (m1.getD j []) + dotPrefix m r2i (m2.getD j []))))

private theorem gram_quadForm_nonneg (n cols : Nat) (M : Nat → Nat → Int) (v : Nat → Int) :
    0 ≤ rangeSum n (fun i => rangeSum n (fun j =>
          v i * rangeSum cols (fun p => M i p * M j p) * v j)) := by
  have h1 :
      rangeSum n (fun i => rangeSum n (fun j =>
        v i * rangeSum cols (fun p => M i p * M j p) * v j)) =
      rangeSum n (fun i => rangeSum n (fun j =>
        rangeSum cols (fun p => (M i p * v i) * (M j p * v j)))) := by
    apply rangeSum_congr; intro i _
    apply rangeSum_congr; intro j _
    rw [← rangeSum_mul_left, ← rangeSum_mul_right]
    apply rangeSum_congr; intro p _
    calc
      v i * (M i p * M j p) * v j
          = (v i * M i p) * (M j p * v j) := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      _ = (M i p * v i) * (M j p * v j) := by rw [Int.mul_comm (v i) (M i p)]
  rw [h1]
  have h2 :
      rangeSum n (fun i => rangeSum n (fun j =>
        rangeSum cols (fun p => (M i p * v i) * (M j p * v j)))) =
      rangeSum n (fun i => rangeSum cols (fun p =>
        rangeSum n (fun j => (M i p * v i) * (M j p * v j)))) := by
    apply rangeSum_congr; intro i _
    exact rangeSum_swap n cols (fun j p => (M i p * v i) * (M j p * v j))
  rw [h2, rangeSum_swap n cols]
  apply rangeSum_nonneg; intro p _
  have hsq :
      rangeSum n (fun i => rangeSum n (fun j => (M i p * v i) * (M j p * v j))) =
      rangeSum n (fun i => M i p * v i) * rangeSum n (fun j => M j p * v j) := by
    rw [← rangeSum_mul_right]
    apply rangeSum_congr; intro i _
    rw [rangeSum_mul_left]
  rw [hsq]
  exact int_sq_nonneg _

private theorem dotPrefix_transpose_eq_matMulEntry (k cols : Nat) (A B : List (List Int))
    (i j : Nat) (hj : j < cols) :
    dotPrefix k (A.getD i []) ((transposeIntMat k cols B).getD j []) = matMulEntry k A B i j := by
  rw [dotPrefix_eq_rangeSum]
  unfold matMulEntry
  apply rangeSum_congr; intro r hr
  change matGet A i r * matGet (transposeIntMat k cols B) j r = matGet A i r * matGet B r j
  rw [matGet_transposeIntMat k cols B j r hj hr]

private theorem kalmanJoseph_eq_entry (n m : Nat) (A Lp K Lr Pnew : List (List Int))
    (h : kalmanJosephCheck n m A Lp K Lr Pnew = true) :
    ∀ i j, i < n → j < n → matGet Pnew i j = josephEntry n m A Lp K Lr i j := by
  unfold kalmanJosephCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, _, _, _, _, hchk⟩
  intro i j hi hj
  have h0 := of_decide_eq_true (rangeAll_sound n _ (rangeAll_sound n _ hchk i hi) j hj)
  rw [dotPrefix_eq_rangeSum, dotPrefix_eq_rangeSum] at h0
  change matGet Pnew i j = _ at h0
  rw [h0]
  unfold josephEntry
  congr 1
  · apply rangeSum_congr; intro p hp
    change matGet ((List.range n).map (fun row => (List.range n).map (fun col =>
             dotPrefix n (A.getD row []) ((transposeIntMat n n Lp).getD col [])))) i p *
           matGet ((List.range n).map (fun row => (List.range n).map (fun col =>
             dotPrefix n (A.getD row []) ((transposeIntMat n n Lp).getD col [])))) j p =
           matMulEntry n A Lp i p * matMulEntry n A Lp j p
    rw [matGet_map_range n n _ i p hi hp, matGet_map_range n n _ j p hj hp,
        dotPrefix_transpose_eq_matMulEntry n n A Lp i p hp,
        dotPrefix_transpose_eq_matMulEntry n n A Lp j p hp]
  · apply rangeSum_congr; intro q hq
    change matGet ((List.range n).map (fun row => (List.range m).map (fun col =>
             dotPrefix m (K.getD row []) ((transposeIntMat m m Lr).getD col [])))) i q *
           matGet ((List.range n).map (fun row => (List.range m).map (fun col =>
             dotPrefix m (K.getD row []) ((transposeIntMat m m Lr).getD col [])))) j q =
           matMulEntry m K Lr i q * matMulEntry m K Lr j q
    rw [matGet_map_range n m _ i q hi hq, matGet_map_range n m _ j q hj hq,
        dotPrefix_transpose_eq_matMulEntry m m K Lr i q hq,
        dotPrefix_transpose_eq_matMulEntry m m K Lr j q hq]

/-- Soundness Theorem:
    For any gain `K`, Joseph-form covariance update preserves Positive Semidefiniteness. -/
theorem kalman_joseph_psd_sound (n m : Nat) (A Lp K Lr Pnew : List (List Int))
    (h : kalmanJosephCheck n m A Lp K Lr Pnew = true) :
    IsPsdMat n Pnew := by
  have hentry := kalmanJoseph_eq_entry n m A Lp K Lr Pnew h
  intro v
  unfold quadFormMat
  have heq :
      rangeSum n (fun i => rangeSum n (fun j => v i * matGet Pnew i j * v j)) =
      rangeSum n (fun i => rangeSum n (fun j =>
        v i * rangeSum n (fun p => matMulEntry n A Lp i p * matMulEntry n A Lp j p) * v j)) +
      rangeSum n (fun i => rangeSum n (fun j =>
        v i * rangeSum m (fun q => matMulEntry m K Lr i q * matMulEntry m K Lr j q) * v j)) := by
    rw [← rangeSum_add]
    apply rangeSum_congr; intro i hi
    rw [← rangeSum_add]
    apply rangeSum_congr; intro j hj
    rw [hentry i j hi hj]
    unfold josephEntry
    rw [Int.mul_add, Int.add_mul]
  unfold quadForm
  rw [heq]
  have h1 := gram_quadForm_nonneg n n (matMulEntry n A Lp) v
  have h2 := gram_quadForm_nonneg n m (matMulEntry m K Lr) v
  omega

/-- Full end-to-end Kalman Joseph-form covariance update specification (`Prop`):
    binds `A = scale·I - K H`, prior covariance `P = Lp Lpᵀ`, measurement noise `R = Lr Lrᵀ`,
    exact Joseph update equation `Pnew = (A Lp)(A Lp)ᵀ + (K Lr)(K Lr)ᵀ`, explicit symmetry
    of `Pnew`, and `IsPsdMat n Pnew`.
    Encoding convention: when callers encode `K = scale · K_true` (so `A = scale·I - K H = scale·(I - K_true H)`),
    the integer covariance matrix `Pnew = (A Lp)(A Lp)ᵀ + (K Lr)(K Lr)ᵀ` represents `scale² · Pnew_true`
    (callers must divide by `scale²` when recovering unscaled covariance units). -/
def KalmanJosephFullSpec (n m : Nat) (scale : Int)
    (H P R A Lp K Lr Pnew : List (List Int)) : Prop :=
  0 < scale ∧
  (∀ i j, i < n → j < n → matGet A i j = (if i = j then scale else 0) - matMulEntry m K H i j) ∧
  (∀ i j, i < n → j < n → matGet P i j = rangeSum n (fun p => matGet Lp i p * matGet Lp j p)) ∧
  (∀ i j, i < m → j < m → matGet R i j = rangeSum m (fun q => matGet Lr i q * matGet Lr j q)) ∧
  (∀ i j, i < n → j < n → matGet Pnew i j = josephEntry n m A Lp K Lr i j) ∧
  (∀ i j, i < n → j < n → matGet Pnew i j = matGet Pnew j i) ∧
  IsPsdMat n Pnew

/-- Executable `O(n³ + n²m + nm² + m³)` checker for `KalmanJosephFullSpec` with exact input
    shape checks and column-transposed `H`/`Lp`/`Lr` + `dotPrefix` across all three matrix products. -/
def kalmanJosephFullCheck (n m : Nat) (scale : Int)
    (H P R A Lp K Lr Pnew : List (List Int)) : Bool :=
  decide (0 < scale) &&
  matShapeCheck H m n &&
  matShapeCheck P n n &&
  matShapeCheck R m m &&
  (let Ht := transposeIntMat m n H
   rangeAll n (fun i =>
     let rowA := A.getD i []
     let rowP := P.getD i []
     let rowLp := Lp.getD i []
     let rowK := K.getD i []
     let rowPnew := Pnew.getD i []
     rangeAll n (fun j =>
       decide (vecGet rowA j = (if i = j then scale else 0) - dotPrefix m rowK (Ht.getD j [])) &&
       decide (vecGet rowP j = dotPrefix n rowLp (Lp.getD j [])) &&
       decide (vecGet rowPnew j = matGet Pnew j i)))) &&
  rangeAll m (fun i =>
    let rowR := R.getD i []
    let rowLr := Lr.getD i []
    rangeAll m (fun j =>
      decide (vecGet rowR j = dotPrefix m rowLr (Lr.getD j [])))) &&
  kalmanJosephCheck n m A Lp K Lr Pnew

/-- Soundness Theorem for full end-to-end Kalman Joseph update. -/
theorem kalman_joseph_full_sound (n m : Nat) (scale : Int)
    (H P R A Lp K Lr Pnew : List (List Int))
    (h : kalmanJosephFullCheck n m scale H P R A Lp K Lr Pnew = true) :
    KalmanJosephFullSpec n m scale H P R A Lp K Lr Pnew := by
  unfold kalmanJosephFullCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hscale, _, _, _, hAP, hRchk, hJos⟩
  have h1 : ∀ i j, i < n → j < n →
      matGet A i j = (if i = j then scale else 0) - matMulEntry m K H i j ∧
      matGet P i j = rangeSum n (fun p => matGet Lp i p * matGet Lp j p) ∧
      matGet Pnew i j = matGet Pnew j i := by
    intro i j hi hj
    have hcell := rangeAll_sound n _ (rangeAll_sound n _ hAP i hi) j hj
    simp only [Bool.and_eq_true, and_assoc] at hcell
    rcases hcell with ⟨hAcell, hPcell, hSymCell⟩
    have hA := of_decide_eq_true hAcell
    rw [dotPrefix_transpose_eq_matMulEntry m n K H i j hj] at hA
    have hP := of_decide_eq_true hPcell
    rw [dotPrefix_eq_rangeSum] at hP
    exact ⟨hA, hP, of_decide_eq_true hSymCell⟩
  have hR : ∀ i j, i < m → j < m →
      matGet R i j = rangeSum m (fun q => matGet Lr i q * matGet Lr j q) := by
    intro i j hi hj
    have hr := of_decide_eq_true (rangeAll_sound m _ (rangeAll_sound m _ hRchk i hi) j hj)
    rw [dotPrefix_eq_rangeSum] at hr
    exact hr
  exact ⟨of_decide_eq_true hscale,
         fun i j hi hj => (h1 i j hi hj).1,
         fun i j hi hj => (h1 i j hi hj).2.1,
         hR,
         kalmanJoseph_eq_entry n m A Lp K Lr Pnew hJos,
         fun i j hi hj => (h1 i j hi hj).2.2,
         kalman_joseph_psd_sound n m A Lp K Lr Pnew hJos⟩

end WorldFold.RegKalman
