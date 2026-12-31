# Changelog

All notable changes to `worldfold` (`WorldFold`) are documented in this file.

## [0.1.0] - 2026-12-31

### Added
- Initial public release of `worldfold` (`WorldFold`, `specVersion = "worldfold-v1"`) on Lean 4.33.0 (`Init`/`Std` only, zero Mathlib, zero `sorry`, zero `native_decide`).
- 21 core specification and soundness modules covering:
  - Core & Composition: `Basic`, `OrderMono`, `BitExact`, `Ieee754`, `Compose`
  - Optimization & Linear Algebra: `Farkas`, `Cholesky`, `QpKkt`, `LpDual`, `RegKalman`, `Spline`
  - Graph, Flow & Conservation: `NetworkGraph`, `Assignment`, `Conservation`
  - Causal Inference & Time-Series: `GraphCausal`, `CausalPit`
  - Statistics, Risk & AI Safety: `StatsRisk`, `Wasserstein`, `Crps`, `ConformalPava`, `LlmSafety`
- Standalone `Examples` suite covering positive certificates, `#print axioms` audits, negative boundary counterexamples, and kernel scaling benchmarks.
- Cryptographic TCB lockfile (`TCB_MANIFEST.sha256`), complete signature catalog (`AUDIT_SURFACE.md`), trust model (`TRUST_MODEL.md`), security policy (`SECURITY.md`), and automated GitHub Actions verification & Sigstore/SLSA release attestation workflows.
