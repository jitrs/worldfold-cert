# Trust Model, Verification Contract, and TCB Boundary (`worldfold`)

## 1. Trusted Computing Base (TCB) and Verification Boundary

When independently verifying `.lean` certificates with `worldfold` (`WorldFold`), **only the following two components belong to the TCB**:

1. **Official Lean 4.33.0 type-checking kernel** (`lake env lean`) and its built-in `.olean` environment replayer (`lake env leanchecker WorldFold`).
2. **Core Specification Library (`WorldFold.lean` + 21 submodules under `WorldFold/*.lean`)** — zero Mathlib, zero external Lean dependencies. Every TCB file hash (including `lakefile.toml`, `lean-toolchain`, and `lake-manifest.json`) is locked in [`TCB_MANIFEST.sha256`](./TCB_MANIFEST.sha256), and every public `Prop` and soundness theorem signature is listed in [`AUDIT_SURFACE.md`](./AUDIT_SURFACE.md).

**Kernel-checked proofs vs. human specification audit:**
- Proof bodies and executable checkers are verified by the Lean 4 kernel and replayed by `leanchecker`.
- Human audit effort focuses on the **public `Prop` specifications** in [`AUDIT_SURFACE.md`](./AUDIT_SURFACE.md) to confirm that each mathematical statement matches the intended requirement without vacuous premises.

Everything else sits **strictly outside the TCB**:
- **External solvers, witness generators, and caller applications** — any solver bug or tampered witness is rejected directly by the Lean 4 kernel.

## 2. Threat Model & Defenses

| Failure Mode / Attack | Defense Layer |
| :--- | :--- |
| Solver bug or tampered witness (suboptimal solution, invalid cut/path/factor) | Executable `*Check` reduces to `false` in the Lean 4 kernel; `rfl` fails immediately. |
| Incomplete proofs (`sorry`), compiler bypass (`native_decide`), or `unsafe` / `@[extern]` | `#print axioms` audit + CI static checks enforce foundational axioms only (`propext`, `Classical.choice`, `Quot.sound`). |
| Goal substitution (proving `True` or a weakened statement instead of the target spec) | Auditors check that the emitted certificate instantiates the intended `Prop` and locks `WorldFold.specVersion = "worldfold-v1"`. |
| Tampering with library files or `.olean` artifacts | `sha256sum -c TCB_MANIFEST.sha256` + `lake env leanchecker WorldFold` environment replay. |
| Silent zero-padding on mismatched vector/matrix dimensions | `VecShape` / `MatShape` and structural list-length checks reject any length mismatch. |

## 3. Input & Semantic-Gap Assumptions

A Lean 4 certificate proves a mathematical relationship **about the concrete data embedded in the certificate**:
- It does **not** attest to upstream data collection integrity outside Lean (for example, whether an external feed faithfully recorded `availTime` timestamps or raw IEEE-754 `UInt64`/`UInt32` bit patterns before passing them to the certificate).
- Bridging from upstream systems to Lean inputs is the responsibility of the caller's ingestion and cryptographic signing pipeline.

## 4. Verification Guarantees & Auditor Checklist

Independent auditors reviewing `worldfold` or verifying an emitted `.lean` certificate can check four properties:

1. **Zero `sorryAx`** — `WorldFold` and `Examples` contain no incomplete proofs; `#print axioms` on any verified theorem reduces strictly to Lean's foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Zero `native_decide`** — neither `Lean.ofReduceBool` nor `Lean.trustCompiler` is used; all executable checkers reduce strictly inside the Lean 4 kernel via `rfl`, keeping the compiler out of the TCB.
3. **Target signature & version check** — when verifying an external `.lean` certificate, auditors should confirm that it locks `WorldFold.specVersion = "worldfold-v1"` and proves the intended `Prop` statement directly (rather than a vacuous goal such as `True`).
4. **Negative counterexample coverage** — [`Examples/EdgeCasesAndBoundaries.lean`](./Examples/EdgeCasesAndBoundaries.lean) includes tampered and boundary counterexamples verifying that core checkers evaluate to `false` on invalid witnesses.

## 5. Guarantee Scope & Out-of-Scope Boundaries

| Category | Scope | Modules / Primitives |
| :---: | :--- | :--- |
| **Universal mathematical theorems** | Universal guarantees over all feasible solutions, paths, flows, cuts, `n!` permutations, monotone functions, strict positive definiteness, exact algebraic continuity, graph path induction, conservation laws, and exact IEEE-754 bit decoding. | `Farkas`, `Cholesky`, `QpKkt`, `LpDual`, `NetworkGraph`, `Assignment`, `GraphCausal`, `RegKalman`, `StatsRisk`, `Wasserstein`, `Crps`, `Spline`, `ConformalPava` (`PavaGlobalOpt`), `LlmSafety` (`CausalMaskSpec`, `LoraMergeEquiv`), `CausalPit` (`PitZeroLookahead`, `PurgedSplitSpec`, `CausalPropagationSpec`), `Conservation`, `Ieee754`, `Compose`. |
| **Structural & finite-sample receipts** | Exact finite-sample coverage counts, byte-interval disjointness, elementwise error bounds, or scalar algebraic identities without out-of-sample distributional assumptions. | `ConformalPava` (`ConformalCoverageSpec`), `BitExact` (`IntervalsDisjoint`), `LlmSafety` (`QuantErrorBound`), `CausalPit` (`DidEstimatorSpec`, `IvWaldSpec`). |
| **Explicitly out of scope** | Hardware-specific kernels, very large dense factorizations beyond default kernel heartbeats (illustrative scaling bounds in `Examples/ScaleBench.lean`: `Cholesky n ≤ 16`, `LpDual` / `ShortestPath n ≤ 32`), and real-valued ULP bounds for transcendental functions (`exp`, `log`, `erf`). | Not certified by this library. |

## 6. Numerical Representation

- **Exact discrete arithmetic** — purely combinatorial, discrete, or exact integer statements with zero rounding error.
- **IEEE-754 bit-level bridge** — `WorldFold.Ieee754` validates raw `UInt64` (`f64`) / `UInt32` (`f32`) bits directly (rejecting `NaN`/`Inf`), decodes exact dyadic values `m · 2^e` (including subnormals), and aligns them losslessly to scaled integers with a bounded shift `0 ≤ e - eBase ≤ 64`, closing the float-to-integer encoding gap.
- **Scaled integer & homogeneous `ℚⁿ` arithmetic** — continuous optimization kernels (`LpDual`, `RegKalman.OlsGlobalOptRat`, `ConformalPava.PavaGlobalOptRat`, `Farkas.farkas_infeasible_rat`) quantify universally over all rational competitors `x = u / D ∈ ℚⁿ` (`D > 0`) without Mathlib; `Cholesky.LdlExactPdSpec` certifies exact rational `L D Lᵀ = A · scale` without square roots; `QpKkt.qp_approx_subopt_bound` gives explicit suboptimality bounds when `tol > 0`.

## 7. License

`worldfold` is licensed under the [Apache License, Version 2.0](./LICENSE).
