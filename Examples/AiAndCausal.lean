import WorldFold

/-!
  Certificate Gallery — Calibration, AI Safety, Temporal Causality, and 3-Stage Composition
  (PIT → PAVA → QP KKT), verified directly by the
  official Lean 4.33.0 kernel (zero `sorry`, zero `native_decide`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Examples.AiAndCausal

theorem spec_version_ok : WorldFold.specVersion = "worldfold-v1" := rfl

-- 1. Weighted Conformal Prediction (90% coverage: alpha = 1/10, 9 of 10 weight covered at q = 3)
theorem conformal_example :
    WorldFold.ConformalPava.ConformalCoverageSpec 4 [1, 2, 3, 5] [3, 3, 3, 1] 10 3 1 10 :=
  WorldFold.ConformalPava.conformal_coverage_sound 4 [1, 2, 3, 5] [3, 3, 3, 1] 10 3 1 10 rfl

-- 2. PAVA Isotonic Regression Global Optimality: y = [4, 2, 6], w = [1, 1, 1] => f = [3, 3, 6]
--    Residuals: [-1, +1, 0], prefix sums: S1 = -1 <= 0, S2 = 0, S3 = 0; jump at k=1 has S2 = 0!
theorem pava_example :
    WorldFold.ConformalPava.PavaGlobalOpt 3 [1, 1, 1] [4, 2, 6] [3, 3, 6] :=
  WorldFold.ConformalPava.pava_global_opt_sound 3 [1, 1, 1] [4, 2, 6] [3, 3, 6] rfl

-- 3. LLM Causal Attention Mask Zero Future Leakage & Future-Value Invariance
def causalAttn : List (List Int) := [[10, 0, 0], [4, 6, 0], [2, 3, 5]]

theorem causal_mask_example :
    WorldFold.LlmSafety.CausalMaskSpec 3 causalAttn :=
  WorldFold.LlmSafety.causal_mask_sound 3 causalAttn rfl

-- 4. LoRA Merge Algebraic Forward Equivalence (W + alpha * B * A = Wmerged)
theorem lora_merge_example :
    WorldFold.LlmSafety.LoraMergeEquiv 2 2 1
      [[1, 2], [3, 4]] [[1], [2]] [[2, -1]] [[5, 0], [11, 0]] 2 :=
  WorldFold.LlmSafety.lora_merge_sound 2 2 1
    [[1, 2], [3, 4]] [[1], [2]] [[2, -1]] [[5, 0], [11, 0]] 2 rfl

-- 5. Safetensors Disjoint Byte Intervals + Quantization Error Bound
theorem safetensors_disjoint_example :
    WorldFold.BitExact.IntervalsDisjoint 3 [0, 64, 192] [64, 192, 256] 256 :=
  WorldFold.BitExact.intervalsDisjoint_sound 3 [0, 64, 192] [64, 192, 256] 256 rfl

theorem quant_error_example :
    WorldFold.LlmSafety.QuantErrorBound 4 [100, -50, 200, 75] [101, -49, 199, 75] 1 :=
  WorldFold.LlmSafety.quant_error_bound_sound 4 [100, -50, 200, 75] [101, -49, 199, 75] 1 rfl

-- 6. Dual-Clock PIT Zero Look-Ahead Barrier
--    Events at s = [10, 20, 35], H = [5, 5, 5], avail = [15, 25, 40]; decision at t = 30 uses [0, 1]
theorem pit_barrier_example :
    WorldFold.CausalPit.PitZeroLookahead 3 2 [10, 20, 35] [5, 5, 5] [15, 25, 40] [0, 1] 30 :=
  WorldFold.CausalPit.pit_barrier_sound 3 2 [10, 20, 35] [5, 5, 5] [15, 25, 40] [0, 1] 30 rfl

-- 7. Purged Time-Series Split + DID + IV Wald
theorem purged_split_example :
    WorldFold.CausalPit.PurgedSplitSpec 5 2 2 [10, 20, 30, 45, 60] [0, 1] [3, 4] 20 :=
  WorldFold.CausalPit.purged_split_sound 5 2 2 [10, 20, 30, 45, 60] [0, 1] [3, 4] 20 rfl

theorem did_example :
    WorldFold.CausalPit.DidEstimatorSpec 15 10 12 9 2 :=
  WorldFold.CausalPit.did_estimator_sound 15 10 12 9 2 rfl

theorem iv_wald_example :
    WorldFold.CausalPit.IvWaldSpec 6 3 20 10 0 :=
  WorldFold.CausalPit.iv_wald_sound 6 3 20 10 0 rfl

-- 8. 3-Stage Dependent Composition: PIT → PAVA → QP KKT
--    Stage 1 (PIT): filters historical events via `used = [0, 1]` at t=30 and projects
--      `y = used.map (vecGet [4, 2, 9]) = [4, 2]` dynamically from the PIT index list
--    Stage 2 (PAVA): isotonic projection of y = [4, 2] produces globally optimal f = [3, 3]
--    Stage 3 (QP KKT): uses f = [3, 3] directly as the box upper bound `ub` for QP min xᵀx - 6·1ᵀx
theorem three_stage_composed_pipeline :
    let pitUsed : List Nat := [0, 1]
    WorldFold.Compose.ChainedCert3Dep
      (fun y : List Int =>
        WorldFold.CausalPit.PitZeroLookahead 3 2 [10, 20, 35] [5, 5, 5] [15, 25, 40] pitUsed 30 ∧
        y = pitUsed.map (WorldFold.vecGet [4, 2, 9]))
      (fun y f : List Int =>
        WorldFold.ConformalPava.PavaGlobalOpt 2 [1, 1] y f)
      (fun ub : List Int =>
        WorldFold.QpKkt.QpKktSpec 2 0 0
          [[2, 0], [0, 2]] [-6, -6] [0, 0] ub [3, 3]
          [] [] [] [] [] [] 1 0 0 0 0)
      ([4, 2] : List Int) ([4, 2] : List Int)
      ([3, 3] : List Int) ([3, 3] : List Int) :=
  WorldFold.Compose.chain_certs3_dep
    ⟨pit_barrier_example, rfl⟩
    rfl
    (WorldFold.ConformalPava.pava_global_opt_sound 2 [1, 1] [4, 2] [3, 3] rfl)
    rfl
    (WorldFold.QpKkt.qp_kkt_sound 2 0 0
      [[2, 0], [0, 2]] [-6, -6] [0, 0] [3, 3] [3, 3]
      [] [] [] [] [] [] 1 0 0 0 0 rfl)

end Examples.AiAndCausal

#print axioms Examples.AiAndCausal.conformal_example
#print axioms Examples.AiAndCausal.pava_example
#print axioms Examples.AiAndCausal.causal_mask_example
#print axioms Examples.AiAndCausal.lora_merge_example
#print axioms Examples.AiAndCausal.safetensors_disjoint_example
#print axioms Examples.AiAndCausal.quant_error_example
#print axioms Examples.AiAndCausal.pit_barrier_example
#print axioms Examples.AiAndCausal.purged_split_example
#print axioms Examples.AiAndCausal.did_example
#print axioms Examples.AiAndCausal.iv_wald_example
#print axioms Examples.AiAndCausal.three_stage_composed_pipeline
