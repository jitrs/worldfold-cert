# Security & Soundness Policy

Because `worldfold` (`WorldFold`) serves as a minimal-TCB formal specification and verification library, **any soundness bug, vacuous specification, unintended axiom dependency, or TCB bypass is treated as a high-severity security vulnerability**.

## Reporting a Vulnerability

Please report soundness or TCB issues privately via **GitHub Private Vulnerability Reporting** on this repository (`Security` → `Report a vulnerability`) rather than opening a public issue.

When reporting, please include:
- The affected module and theorem/specification name (from [`AUDIT_SURFACE.md`](./AUDIT_SURFACE.md))
- A minimal `.lean` counterexample demonstrating the issue (e.g., an invalid witness accepted by a `*Check` function, or a proof of `False`)
- The Lean toolchain version (`lean --version`)

## Scope

- **In scope**: Soundness bugs, vacuous or weakened `Prop` specifications in `WorldFold/*.lean`, unintended axiom dependencies (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`), and `TCB_MANIFEST.sha256` integrity issues.
- **Out of scope**: Bugs in external untrusted solvers or upstream data ingestion pipelines outside Lean (see [`TRUST_MODEL.md`](./TRUST_MODEL.md)).
