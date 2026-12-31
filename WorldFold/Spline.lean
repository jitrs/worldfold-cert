import WorldFold.Basic

/-!
  `WorldFold.Spline` — Soundness theorem for Natural Cubic Splines
  over exact integer polynomials (`S_i(t) = a_i + b_i t + c_i t² + d_i t³` on `[0, h_i]`, where
  knot values `y` are pre-scaled to share the common integer denominator of `(a, b, c, d)`):
  1. Positive knot spacing `h_i > 0`;
  2. Exact left & right knot interpolation (`S_i(0) = y_i`, `S_i(h_i) = y_{i+1}`, hence `C⁰`);
  3. Exact interior `C¹` continuity (`S_i'(h_i) = S_{i+1}'(0)`);
  4. Exact interior `C²` continuity (`S_i''(h_i) = S_{i+1}''(0)`);
  5. Natural boundary conditions (`S_0''(0) = 0`, `S_{k-1}''(h_{k-1}) = 0`).
-/

namespace WorldFold.Spline

/-- Evaluates cubic segment `i` at local offset `t`: `a_i + b_i t + c_i t² + d_i t³`. -/
def evalSpline (a b c d : List Int) (i : Nat) (t : Int) : Int :=
  vecGet a i + vecGet b i * t + vecGet c i * (t * t) + vecGet d i * (t * t * t)

/-- Evaluates first derivative `S_i'(t) = b_i + 2 c_i t + 3 d_i t²`. -/
def evalDeriv1 (b c d : List Int) (i : Nat) (t : Int) : Int :=
  vecGet b i + 2 * vecGet c i * t + 3 * vecGet d i * (t * t)

/-- Evaluates second derivative `S_i''(t) = 2 c_i + 6 d_i t`. -/
def evalDeriv2 (c d : List Int) (i : Nat) (t : Int) : Int :=
  2 * vecGet c i + 6 * vecGet d i * t

/-- Full Natural Cubic Spline algebraic continuity specification (`Prop`). -/
def NaturalCubicSplineSpec (k : Nat) (h y a b c d : List Int) : Prop :=
  0 < k ∧
  (∀ i, i < k → 0 < vecGet h i) ∧
  (∀ i, i < k →
    evalSpline a b c d i 0 = vecGet y i ∧
    evalSpline a b c d i (vecGet h i) = vecGet y (i + 1)) ∧
  (∀ i, i + 1 < k →
    evalSpline a b c d i (vecGet h i) = evalSpline a b c d (i + 1) 0 ∧
    evalDeriv1 b c d i (vecGet h i) = evalDeriv1 b c d (i + 1) 0 ∧
    evalDeriv2 c d i (vecGet h i) = evalDeriv2 c d (i + 1) 0) ∧
  evalDeriv2 c d 0 0 = 0 ∧
  evalDeriv2 c d (k - 1) (vecGet h (k - 1)) = 0

/-- Structural O(k) traversal checker for knot positivity, interpolation (`C⁰`), interior
    `C¹`/`C²` continuity, and right natural boundary condition (avoids O(k²) `List.getD`). -/
private def splineSegSteps : Nat → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | 0, _, _, _, _, _, _ => true
  | 1, h, y, a, b, c, d =>
    let hi := h.headD 0
    let yi := y.headD 0
    let yNext := y.tail.headD 0
    let ai := a.headD 0
    let bi := b.headD 0
    let ci := c.headD 0
    let di := d.headD 0
    decide (0 < hi) &&
    decide (ai = yi) &&
    decide (ai + bi * hi + ci * (hi * hi) + di * (hi * hi * hi) = yNext) &&
    decide (2 * ci + 6 * di * hi = 0)
  | m + 2, h, y, a, b, c, d =>
    let hi := h.headD 0
    let yi := y.headD 0
    let yNext := y.tail.headD 0
    let ai := a.headD 0
    let bi := b.headD 0
    let ci := c.headD 0
    let di := d.headD 0
    let bNext := b.tail.headD 0
    let cNext := c.tail.headD 0
    decide (0 < hi) &&
    decide (ai = yi) &&
    decide (ai + bi * hi + ci * (hi * hi) + di * (hi * hi * hi) = yNext) &&
    decide (bi + 2 * ci * hi + 3 * di * (hi * hi) = bNext) &&
    decide (2 * ci + 6 * di * hi = 2 * cNext) &&
    splineSegSteps (m + 1) h.tail y.tail a.tail b.tail c.tail d.tail

/-- Executable O(k) structural-traversal checker for Natural Cubic Spline `C⁰ / C¹ / C²`
    continuity, natural boundaries, and exact list lengths (rejects silent zero-padding). -/
def naturalCubicSplineCheck (k : Nat) (h y a b c d : List Int) : Bool :=
  decide (0 < k) &&
  vecShapeCheck h k &&
  vecShapeCheck y (k + 1) &&
  vecShapeCheck a k &&
  vecShapeCheck b k &&
  vecShapeCheck c k &&
  vecShapeCheck d k &&
  decide (2 * c.headD 0 = 0) &&
  splineSegSteps k h y a b c d

private theorem evalSpline_zero (a b c d : List Int) (i : Nat) :
    evalSpline a b c d i 0 = vecGet a i := by
  unfold evalSpline; omega

private theorem evalDeriv1_zero (b c d : List Int) (i : Nat) :
    evalDeriv1 b c d i 0 = vecGet b i := by
  unfold evalDeriv1; omega

private theorem evalDeriv2_zero (c d : List Int) (i : Nat) :
    evalDeriv2 c d i 0 = 2 * vecGet c i := by
  unfold evalDeriv2; omega

private theorem splineSegSteps_sound :
    ∀ (k : Nat) (h y a b c d : List Int),
    0 < k →
    splineSegSteps k h y a b c d = true →
    (∀ i, i < k → 0 < vecGet h i) ∧
    (∀ i, i < k →
      evalSpline a b c d i 0 = vecGet y i ∧
      evalSpline a b c d i (vecGet h i) = vecGet y (i + 1)) ∧
    (∀ i, i + 1 < k →
      evalDeriv1 b c d i (vecGet h i) = evalDeriv1 b c d (i + 1) 0 ∧
      evalDeriv2 c d i (vecGet h i) = evalDeriv2 c d (i + 1) 0) ∧
    evalDeriv2 c d (k - 1) (vecGet h (k - 1)) = 0
  | 0, _, _, _, _, _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | 1, h, y, a, b, c, d, _, hchk => by
    unfold splineSegSteps at hchk
    dsimp only at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
    rw [vecGet_headD h, vecGet_headD y, vecGet_headD y.tail, vecGet_tail y 0,
        vecGet_headD a, vecGet_headD b, vecGet_headD c, vecGet_headD d] at hchk
    refine ⟨?_, ?_, fun _ hi => False.elim (by omega), ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact of_decide_eq_true hchk.1.1.1
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨by rw [evalSpline_zero]; exact of_decide_eq_true hchk.1.1.2,
             of_decide_eq_true hchk.1.2⟩
    · exact of_decide_eq_true hchk.2
  | m + 2, h, y, a, b, c, d, _, hchk => by
    unfold splineSegSteps at hchk
    dsimp only at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
    rw [vecGet_headD h, vecGet_headD y, vecGet_headD y.tail, vecGet_tail y 0,
        vecGet_headD a, vecGet_headD b, vecGet_headD c, vecGet_headD d,
        vecGet_headD b.tail, vecGet_tail b 0, vecGet_headD c.tail, vecGet_tail c 0] at hchk
    rcases splineSegSteps_sound (m + 1) h.tail y.tail a.tail b.tail c.tail d.tail
      (Nat.zero_lt_succ m) hchk.2 with ⟨hh_rec, hint_rec, hcd_rec, hrb_rec⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact of_decide_eq_true hchk.1.1.1.1.1
      | succ j => rw [← vecGet_tail h j]; exact hh_rec j (by omega)
    · intro i hi
      cases i with
      | zero =>
        exact ⟨by rw [evalSpline_zero]; exact of_decide_eq_true hchk.1.1.1.1.2,
               of_decide_eq_true hchk.1.1.1.2⟩
      | succ j =>
        have hr := hint_rec j (by omega)
        unfold evalSpline at hr ⊢
        rw [vecGet_tail a j, vecGet_tail b j, vecGet_tail c j, vecGet_tail d j,
            vecGet_tail h j, vecGet_tail y j, vecGet_tail y (j + 1)] at hr
        exact hr
    · intro i hi
      cases i with
      | zero =>
        exact ⟨by rw [evalDeriv1_zero]; exact of_decide_eq_true hchk.1.1.2,
               by rw [evalDeriv2_zero]; exact of_decide_eq_true hchk.1.2⟩
      | succ j =>
        have hr := hcd_rec j (by omega)
        unfold evalDeriv1 evalDeriv2 at hr ⊢
        rw [vecGet_tail b j, vecGet_tail c j, vecGet_tail d j, vecGet_tail h j,
            vecGet_tail b (j + 1), vecGet_tail c (j + 1), vecGet_tail d (j + 1)] at hr
        exact hr
    · unfold evalDeriv2 at hrb_rec ⊢
      have hidx : (m + 1) - 1 = m := by omega
      have hidx2 : (m + 2) - 1 = m + 1 := by omega
      rw [hidx] at hrb_rec
      rw [hidx2, ← vecGet_tail c m, ← vecGet_tail d m, ← vecGet_tail h m]
      exact hrb_rec

/-- Soundness Theorem for Natural Cubic Spline `C⁰/C¹/C²` & natural boundaries. -/
theorem natural_cubic_spline_sound (k : Nat) (h y a b c d : List Int)
    (hchk : naturalCubicSplineCheck k h y a b c d = true) :
    NaturalCubicSplineSpec k h y a b c d := by
  unfold naturalCubicSplineCheck at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hk0, _, _, _, _, _, _, hlb0, hsteps⟩
  have hk : 0 < k := of_decide_eq_true hk0
  have hlb : evalDeriv2 c d 0 0 = 0 := by
    rw [evalDeriv2_zero, ← vecGet_headD c]
    exact of_decide_eq_true hlb0
  rcases splineSegSteps_sound k h y a b c d hk hsteps with ⟨hh, hint, hcd, hrb⟩
  refine ⟨hk, hh, hint, fun i hi => ?_, hlb, hrb⟩
  have hc0 : evalSpline a b c d i (vecGet h i) = evalSpline a b c d (i + 1) 0 := by
    rw [(hint i (by omega)).2, (hint (i + 1) hi).1]
  exact ⟨hc0, (hcd i hi).1, (hcd i hi).2⟩

end WorldFold.Spline
