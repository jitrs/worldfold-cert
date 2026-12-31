import WorldFold.Basic

/-!
  `WorldFold.BitExact` — Bit-exact byte-interval layout Soundness template
  (shared foundation for Safetensors / memory-slab non-overlapping layout certificates).

  Empty intervals `[a, a)` are valid when positioned at or outside other intervals
  (`a ≤ start_j` or `stop_j ≤ a`), and are intentionally forbidden strictly inside
  a non-empty interval `(start_j, stop_j)` so slab boundaries remain non-interleaving.
-/

namespace WorldFold.BitExact

/-- Family of `n` `[start, stop)` byte intervals that are exact-length, well-formed,
    and pairwise non-overlapping. -/
def IntervalsDisjoint (n : Nat) (starts stops : List Nat) (totalBytes : Nat) : Prop :=
  starts.length = n ∧ stops.length = n ∧
  (∀ i, i < n → natGet starts i ≤ natGet stops i ∧ natGet stops i ≤ totalBytes) ∧
  (∀ i j, i < n → j < n → i ≠ j →
    natGet stops i ≤ natGet starts j ∨ natGet stops j ≤ natGet starts i)

/-- Structural O(n) well-formedness checker for `[start_i, stop_i) ⊆ [0, totalBytes]`. -/
private def intervalsWellFormedSteps : Nat → List Nat → List Nat → Nat → Bool
  | 0, [], [], _ => true
  | k + 1, s :: ss, e :: es, totalBytes =>
    decide (s ≤ e) && decide (e ≤ totalBytes) && intervalsWellFormedSteps k ss es totalBytes
  | _, _, _, _ => false

/-- Structural O(k) check that `[s0, e0)` is disjoint from all `k` intervals `(ss, es)`. -/
private def disjointFromOne (s0 e0 : Nat) : Nat → List Nat → List Nat → Bool
  | 0, [], [] => true
  | k + 1, s :: ss, e :: es =>
    (decide (e0 ≤ s) || decide (e ≤ s0)) && disjointFromOne s0 e0 k ss es
  | _, _, _ => false

/-- Structural O(n²) traversal pairwise-disjointness checker (avoids O(n³) `List.getD` reduction). -/
private def pairwiseDisjointSteps : Nat → List Nat → List Nat → Bool
  | 0, [], [] => true
  | k + 1, s :: ss, e :: es =>
    disjointFromOne s e k ss es && pairwiseDisjointSteps k ss es
  | _, _, _ => false

/-- Executable O(n²) structural-traversal checker for exact-length, well-formed, pairwise-disjoint byte intervals. -/
def intervalsDisjointCheck (n : Nat) (starts stops : List Nat) (totalBytes : Nat) : Bool :=
  intervalsWellFormedSteps n starts stops totalBytes &&
  pairwiseDisjointSteps n starts stops

private theorem intervalsWellFormedSteps_sound :
    ∀ (n : Nat) (starts stops : List Nat) (totalBytes : Nat),
    intervalsWellFormedSteps n starts stops totalBytes = true →
    starts.length = n ∧ stops.length = n ∧
    ∀ i, i < n → natGet starts i ≤ natGet stops i ∧ natGet stops i ≤ totalBytes
  | 0, [], [], _, _ =>
    ⟨rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | 0, _ :: _, _, _, h => Bool.noConfusion h
  | 0, [], _ :: _, _, h => Bool.noConfusion h
  | _ + 1, [], _, _, h => Bool.noConfusion h
  | _ + 1, _ :: _, [], _, h => Bool.noConfusion h
  | k + 1, s :: ss, e :: es, totalBytes, h => by
    unfold intervalsWellFormedSteps at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rcases intervalsWellFormedSteps_sound k ss es totalBytes h.2 with ⟨hsl, hel, hwf⟩
    refine ⟨by simp [hsl], by simp [hel], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [natGet, List.getD_cons_zero]
      exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2⟩
    | succ j =>
      simp only [natGet, List.getD_cons_succ]
      exact hwf j (Nat.lt_of_succ_lt_succ hi)

private theorem disjointFromOne_sound :
    ∀ (s0 e0 k : Nat) (ss es : List Nat),
    disjointFromOne s0 e0 k ss es = true →
    ∀ j, j < k → e0 ≤ natGet ss j ∨ natGet es j ≤ s0
  | _, _, 0, [], [], _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _, _, 0, _ :: _, _, h, _, _ => Bool.noConfusion h
  | _, _, 0, [], _ :: _, h, _, _ => Bool.noConfusion h
  | _, _, _ + 1, [], _, h, _, _ => Bool.noConfusion h
  | _, _, _ + 1, _ :: _, [], h, _, _ => Bool.noConfusion h
  | s0, e0, k + 1, s :: ss, e :: es, h, j, hj => by
    unfold disjointFromOne at h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    cases j with
    | zero =>
      simp only [natGet, List.getD_cons_zero]
      rcases h.1 with h1 | h2
      · exact Or.inl (of_decide_eq_true h1)
      · exact Or.inr (of_decide_eq_true h2)
    | succ m =>
      simp only [natGet, List.getD_cons_succ]
      exact disjointFromOne_sound s0 e0 k ss es h.2 m (Nat.lt_of_succ_lt_succ hj)

private theorem pairwiseDisjointSteps_sound :
    ∀ (n : Nat) (starts stops : List Nat),
    pairwiseDisjointSteps n starts stops = true →
    ∀ i j, i < j → j < n →
      natGet stops i ≤ natGet starts j ∨ natGet stops j ≤ natGet starts i
  | 0, [], [], _, _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | 0, _ :: _, _, h, _, _, _, _ => Bool.noConfusion h
  | 0, [], _ :: _, h, _, _, _, _ => Bool.noConfusion h
  | _ + 1, [], _, h, _, _, _, _ => Bool.noConfusion h
  | _ + 1, _ :: _, [], h, _, _, _, _ => Bool.noConfusion h
  | k + 1, s :: ss, e :: es, h, i, j, hij, hj => by
    unfold pairwiseDisjointSteps at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (Nat.lt_irrefl 0 hij)
      | succ m =>
        simp only [natGet, List.getD_cons_zero, List.getD_cons_succ]
        exact disjointFromOne_sound s e k ss es h.1 m (Nat.lt_of_succ_lt_succ hj)
    | succ i' =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ hij)
      | succ j' =>
        simp only [natGet, List.getD_cons_succ]
        exact pairwiseDisjointSteps_sound k ss es h.2 i' j'
          (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

theorem intervalsDisjoint_sound (n : Nat) (starts stops : List Nat) (totalBytes : Nat)
    (h : intervalsDisjointCheck n starts stops totalBytes = true) :
    IntervalsDisjoint n starts stops totalBytes := by
  unfold intervalsDisjointCheck at h
  rw [Bool.and_eq_true] at h
  rcases intervalsWellFormedSteps_sound n starts stops totalBytes h.1 with ⟨hsl, hel, hwf⟩
  have hpw := pairwiseDisjointSteps_sound n starts stops h.2
  refine ⟨hsl, hel, hwf, fun i j hi hj hne => ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpw i j hlt hj
  · exact (hpw j i hgt hi).symm

end WorldFold.BitExact
