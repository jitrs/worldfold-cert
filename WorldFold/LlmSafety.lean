import WorldFold.Basic

/-!
  `WorldFold.LlmSafety` — Soundness theorems for LLM & DL inference safety:
  1. Causal Attention Mask Zero Future Leakage & Future-Value Invariance (`causal_mask_sound`):
     takes normalized multiplicative attention weights (including diagonal, not additive `-∞` masks)
     and proves fixed-weight non-interference with respect to future Value vectors `V`.
  2. LoRA Weight Merge Exact Algebraic Forward Equivalence (`lora_merge_sound`):
     `alpha` absorbs any pre-scaled factor (e.g. `lora_alpha / r` in common integer units).
  3. Quantization Entrywise & L1 Total Error Bound (`quant_error_bound_sound`; posterior
     vector error receipt).
-/

namespace WorldFold.LlmSafety

/-! ### 1. Causal Attention Mask Zero Future Leakage -/

/-- Genuine Causal Attention Mask Specification (`Prop`) for a fixed normalized multiplicative
    attention weight matrix `mask`:
    1. Strictly zero weight on all future positions (`i < j → mask[i, j] = 0`);
    2. Fixed-Weight Future-Value Invariance: for ANY two value sequences `V1, V2 : Nat → Int`
       agreeing on the past and present (`∀ j ≤ i, V1 j = V2 j`), the attention output at `i`
       is identical (does not cover attention weights that themselves depend on future inputs). -/
def CausalMaskSpec (seqLen : Nat) (mask : List (List Int)) : Prop :=
  (∀ i j, i < seqLen → j < seqLen → i < j → matGet mask i j = 0) ∧
  ∀ i, i < seqLen → ∀ V1 V2 : Nat → Int,
    (∀ j, j ≤ i → V1 j = V2 j) →
    rangeSum seqLen (fun j => matGet mask i j * V1 j) =
      rangeSum seqLen (fun j => matGet mask i j * V2 j)

/-- Executable checker for strict causal lower-triangularity of attention weights
    with exact `seqLen × seqLen` shape check (rejects silent zero-padding). -/
def causalMaskCheck (seqLen : Nat) (mask : List (List Int)) : Bool :=
  matShapeCheck mask seqLen seqLen &&
  rangeAll seqLen (fun i =>
    rangeAll seqLen (fun j => !(decide (i < j)) || decide (matGet mask i j = 0)))

/-- Soundness Theorem for Causal Attention Mask Zero Future Leakage. -/
theorem causal_mask_sound (seqLen : Nat) (mask : List (List Int))
    (h : causalMaskCheck seqLen mask = true) :
    CausalMaskSpec seqLen mask := by
  unfold causalMaskCheck at h
  rw [Bool.and_eq_true] at h
  have hzero : ∀ i j, i < seqLen → j < seqLen → i < j → matGet mask i j = 0 := by
    intro i j hi hj hij
    have h1 := rangeAll_sound seqLen _ (rangeAll_sound seqLen _ h.2 i hi) j hj
    rw [Bool.or_eq_true, decide_eq_true hij] at h1
    rcases h1 with hf | heq
    · exact Bool.noConfusion hf
    · exact of_decide_eq_true heq
  refine ⟨hzero, ?_⟩
  intro i hi V1 V2 hpast
  apply rangeSum_congr; intro j hj
  by_cases hle : j ≤ i
  · rw [hpast j hle]
  · have hlt : i < j := by omega
    rw [hzero i j hi hj hlt, Int.zero_mul, Int.zero_mul]

/-! ### 2. LoRA Weight Merge Exact Algebraic Forward Equivalence -/

/-- Exact LoRA weight merge equivalence (`Prop`, where `alpha` includes any pre-scaled `lora_alpha / r`):
    For EVERY input vector `x : Nat → Int` and every output row `i < m`,
    `(W_merged · x)_i = (W · x)_i + α · (B · (A · x))_i`. -/
def LoraMergeEquiv (m n r : Nat) (W B A Wmerged : List (List Int)) (alpha : Int) : Prop :=
  ∀ (x : Nat → Int) (i : Nat), i < m →
    rangeSum n (fun j => matGet Wmerged i j * x j) =
      rangeSum n (fun j => matGet W i j * x j) +
      alpha * rangeSum r (fun p => matGet B i p * rangeSum n (fun j => matGet A p j * x j))

/-- Executable `O(r·n·(r+n) + m·n·r)` checker verifying exact matrix shapes and
    `Wmerged[i, j] = W[i, j] + alpha * ∑_p B[i, p] * A[p, j]` via transposed `A` and `dotPrefix`. -/
def loraMergeCheck (m n r : Nat) (W B A Wmerged : List (List Int)) (alpha : Int) : Bool :=
  matShapeCheck W m n &&
  matShapeCheck B m r &&
  matShapeCheck A r n &&
  matShapeCheck Wmerged m n &&
  let At := transposeIntMat r n A
  rangeAll m (fun i =>
    let rowW := W.getD i []
    let rowWm := Wmerged.getD i []
    let rowB := B.getD i []
    rangeAll n (fun j =>
      decide (vecGet rowWm j = vecGet rowW j + alpha * dotPrefix r rowB (At.getD j []))))

/-- Soundness Theorem for LoRA Merge Forward Equivalence. -/
theorem lora_merge_sound (m n r : Nat) (W B A Wmerged : List (List Int)) (alpha : Int)
    (h : loraMergeCheck m n r W B A Wmerged alpha = true) :
    LoraMergeEquiv m n r W B A Wmerged alpha := by
  unfold loraMergeCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨_, _, _, _, hchk⟩
  intro x i hi
  have hrow :
      rangeSum n (fun j => matGet Wmerged i j * x j) =
      rangeSum n (fun j =>
        matGet W i j * x j +
        alpha * rangeSum r (fun p => (matGet B i p * matGet A p j) * x j)) := by
    apply rangeSum_congr; intro j hj
    have hij := of_decide_eq_true (rangeAll_sound n _ (rangeAll_sound m _ hchk i hi) j hj)
    rw [dotPrefix_eq_rangeSum] at hij
    have hdot :
        rangeSum r (fun p => vecGet (B.getD i []) p * vecGet ((transposeIntMat r n A).getD j []) p) =
        rangeSum r (fun p => matGet B i p * matGet A p j) := by
      apply rangeSum_congr; intro p hp
      change matGet B i p * matGet (transposeIntMat r n A) j p = matGet B i p * matGet A p j
      rw [matGet_transposeIntMat r n A j p hj hp]
    rw [hdot] at hij
    change matGet Wmerged i j =
      matGet W i j + alpha * rangeSum r (fun p => matGet B i p * matGet A p j) at hij
    rw [hij, Int.add_mul, Int.mul_assoc, ← rangeSum_mul_right]
  rw [hrow, rangeSum_add, rangeSum_mul_left, rangeSum_swap n r]
  congr 2
  apply rangeSum_congr; intro p _
  rw [← rangeSum_mul_left]
  apply rangeSum_congr; intro j _
  rw [Int.mul_assoc]

/-! ### 3. Quantization Entrywise & L1 Total Error Bound -/

/-- Quantization Posterior Vector Error Bound (`Prop`):
    1. Entrywise bound `|orig[i] - dequant[i]| ≤ maxErr` for all `i < n`;
    2. Total L1 error bound `∑_{i < n} |orig[i] - dequant[i]| ≤ n * maxErr`. -/
def QuantErrorBound (n : Nat) (orig dequant : List Int) (maxErr : Nat) : Prop :=
  (∀ i, i < n → absDiffInt (vecGet orig i) (vecGet dequant i) ≤ (maxErr : Int)) ∧
  rangeSum n (fun i => absDiffInt (vecGet orig i) (vecGet dequant i)) ≤ (n : Int) * (maxErr : Int)

/-- Structural O(n) traversal dual-list checker for exact-length quantization error bounds. -/
private def quantErrorSteps : Nat → List Int → List Int → Nat → Bool
  | 0, [], [], _ => true
  | k + 1, o :: os, d :: ds, maxErr =>
    decide (absDiffInt o d ≤ (maxErr : Int)) && quantErrorSteps k os ds maxErr
  | _, _, _, _ => false

private theorem quantErrorSteps_sound : ∀ (n : Nat) (orig dequant : List Int) (maxErr : Nat),
    quantErrorSteps n orig dequant maxErr = true →
    ∀ i, i < n → absDiffInt (vecGet orig i) (vecGet dequant i) ≤ (maxErr : Int)
  | 0, [], [], _, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | 0, _ :: _, _, _, h, _, _ => Bool.noConfusion h
  | 0, [], _ :: _, _, h, _, _ => Bool.noConfusion h
  | _ + 1, [], _, _, h, _, _ => Bool.noConfusion h
  | _ + 1, _ :: _, [], _, h, _, _ => Bool.noConfusion h
  | k + 1, o :: os, d :: ds, maxErr, h, i, hi => by
    unfold quantErrorSteps at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => simp only [vecGet, List.getD_cons_zero]; exact of_decide_eq_true h.1
    | succ j =>
      simp only [vecGet, List.getD_cons_succ]
      exact quantErrorSteps_sound k os ds maxErr h.2 j (Nat.lt_of_succ_lt_succ hi)

/-- Executable O(n) structural-traversal checker for exact-length quantization entrywise error bound
    (rejects silent zero-padding). -/
def quantErrorCheck (n : Nat) (orig dequant : List Int) (maxErr : Nat) : Bool :=
  quantErrorSteps n orig dequant maxErr

/-- Soundness Theorem for Quantization Error Bound. -/
theorem quant_error_bound_sound (n : Nat) (orig dequant : List Int) (maxErr : Nat)
    (h : quantErrorCheck n orig dequant maxErr = true) :
    QuantErrorBound n orig dequant maxErr := by
  have hentry := quantErrorSteps_sound n orig dequant maxErr h
  refine ⟨hentry, ?_⟩
  have hle := rangeSum_le_rangeSum n
    (fun i => absDiffInt (vecGet orig i) (vecGet dequant i))
    (fun _ => (maxErr : Int))
    hentry
  rw [rangeSum_const] at hle
  exact hle

end WorldFold.LlmSafety
