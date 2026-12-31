# WorldFold

[![Verify](https://github.com/jitrs/worldfold-cert/actions/workflows/verify.yml/badge.svg)](https://github.com/jitrs/worldfold-cert/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.0-blue)](./lean-toolchain)
[![Dependencies](https://img.shields.io/badge/Mathlib-zero-brightgreen)](./lakefile.toml)
[![License](https://img.shields.io/badge/License-Apache_2.0-orange.svg)](./LICENSE)

**Prove that a model's output is mathematically valid—without asking anyone to trust the model or inspect its code and weights.**

When an optimization, graph, causal, numerical, or AI model outputs a result—an optimal solution or shortest path, a leak-free time-series split, a valid causal adjustment set, a conserved flow, or an equivalent merged LoRA weight—how can an independent verifier be sure it is actually right?

WorldFold provides 21 domain-agnostic Lean 4 specification and soundness modules. A model attaches a small `.lean` certificate to its output; anyone can run Lean 4 on that certificate to independently verify the result. If the model has a bug or the output is tampered with, Lean 4 rejects it.

- **Zero dependencies** — pure Lean 4 (`Init` / `Std`), no Mathlib.
- **No shortcuts** — zero `sorry`, zero `native_decide`, zero `unsafe`; theorems depend only on Lean's foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Auditable surface** — 21 core modules (+ root `WorldFold.lean`); proof bodies are kernel-checked, and human audit focuses on the public `Prop` specifications in [`AUDIT_SURFACE.md`](./AUDIT_SURFACE.md), locked by [`TCB_MANIFEST.sha256`](./TCB_MANIFEST.sha256).

## Add as a Lake Dependency

Add `worldfold` to your `lakefile.toml`:

```toml
[[require]]
name = "worldfold"
git = "https://github.com/jitrs/worldfold-cert"
rev = "v0.1.0"
```

## Minimal Example

```lean
import WorldFold

-- Lock specification version
theorem spec_version_ok : WorldFold.specVersion = "worldfold-v1" := rfl

-- Certify that 3 byte intervals [0,64), [64,192), [192,256) in a 256-byte buffer
-- are well-formed, in-bounds, and pairwise disjoint (verified in-kernel via `rfl`)
theorem buffer_layout_disjoint :
    WorldFold.BitExact.IntervalsDisjoint 3 [0, 64, 192] [64, 192, 256] 256 :=
  WorldFold.BitExact.intervalsDisjoint_sound 3 [0, 64, 192] [64, 192, 256] 256 rfl

#print axioms buffer_layout_disjoint
-- 'buffer_layout_disjoint' depends on axioms: [propext]
```

## Quickstart & Independent Verification

Requires Lean 4 pinned in [`lean-toolchain`](./lean-toolchain) (`leanprover/lean4:v4.33.0`).

```bash
# Verify cryptographic TCB manifest
sha256sum -c TCB_MANIFEST.sha256

# Build all 21 core modules
lake build

# Verify all standalone examples (including #print axioms checks)
lake build Examples

# Replay all .olean environments with Lean 4's built-in kernel checker
lake env leanchecker WorldFold
```

Release tarballs on GitHub Releases also include `SHA256SUMS` (verifiable with standard `sha256sum -c`) and Sigstore/SLSA build provenance attestations visible directly on the GitHub Releases page.

## Module Overview (21 Modules)

| Category | Modules |
| :--- | :--- |
| **Core & Composition** | `Basic` (`specVersion`, `dotPrefix`, `VecShape`, `MatShape`), `OrderMono`, `BitExact`, `Ieee754` (`f64`/`f32` exact bit-level dyadic bridge), `Compose` (`ChainedCert`, `ChainedCert3`, error-budget chains) |
| **Convex Optimization & LinAlg** | `Farkas`, `Cholesky` ($LL^\top$ & exact rational $LDL^\top$), `QpKkt` (`QpKktSpec` & atomic `QpExactGlobalOpt`), `LpDual` ($\mathbb{Z}^n$ & $\mathbb{Q}^n$ strong duality / infeasibility), `RegKalman` (OLS, Ridge, Joseph-form Kalman PSD & exact update), `Spline` |
| **Combinatorial, Flow & Conservation** | `NetworkGraph` (Shortest Path, Negative Cycle, Longest Path, Max-Flow Min-Cut, Min-Cost Flow), `Assignment` (Hungarian optimal matching), `Conservation` (Multi-period double-entry ledger & discrete flux conservation) |
| **Causal Inference & Time-Series** | `GraphCausal` (DAG / Cycle, Bayes-Ball d-separation / Active Trail, Pearl Backdoor / Minimal Backdoor, `SID = 0`), `CausalPit` (Dual-Clock PIT Zero Look-Ahead, Purged CV Split, Dual-Clock Causal Propagation Delay, DiD, IV Wald) |
| **Statistics, Risk & AI Safety** | `StatsRisk` (Min-CVaR dual lower bound & fractional scaled dual, Benjamini-Hochberg FDR), `Wasserstein` (1D $W_1$ optimal transport), `Crps` (Ensemble CRPS), `ConformalPava` (Weighted calibration coverage & $O(n)$ PAVA global optimality), `LlmSafety` (Causal mask, LoRA merge equivalence, quantization error bound) |

## Audit & Security

- [`AUDIT_SURFACE.md`](./AUDIT_SURFACE.md) — Complete catalog of every public `Prop` specification and soundness theorem signature.
- [`TRUST_MODEL.md`](./TRUST_MODEL.md) — TCB boundary, threat model, input assumptions, guarantee scope, and numerical representation.
- [`TCB_MANIFEST.sha256`](./TCB_MANIFEST.sha256) — SHA-256 manifest of all TCB files.
- [`SECURITY.md`](./SECURITY.md) — Responsible disclosure for soundness or TCB issues.
- [`CHANGELOG.md`](./CHANGELOG.md) — Release history.

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
