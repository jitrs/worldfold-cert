import WorldFold.Basic

/-!
  `WorldFold.Compose` — Cross-certificate composition & error-budget chaining:
  - Non-dependent `ChainedCert` / `ChainedCert3` composition predicates.
  - Dependent `ChainedCertDep` / `ChainedCert3Dep` binding stage predicates directly to shared
    interface values, plus scale-tagged `ScaledIntVec` / `ScaledIntMat` preventing cross-`eBase`
    stitching across `Ieee754` boundaries.
  - Global `IsLipschitzInt` + `error_budget_lipschitz`, additive `error_budget_add`, and exact-length
    `VecInfErrLe` / `vec_error_budget_add`.
-/

namespace WorldFold.Compose

/-- Scale-tagged integer vector interface carrying dimension `n`, dyadic base exponent `eBase`,
    and integer payload `values` (prevents stitching vectors with mismatched `eBase`). -/
structure ScaledIntVec where
  n : Nat
  eBase : Int
  values : List Int
  deriving DecidableEq

/-- Scale-tagged integer matrix interface carrying shape `(m, n)`, dyadic base exponent `eBase`,
    and row-major integer payload `values`. -/
structure ScaledIntMat where
  m : Nat
  n : Nat
  eBase : Int
  values : List (List Int)
  deriving DecidableEq

/-- Composes two certificates `P` and `Q` joined by an interface value equality `outA = inB`. -/
def ChainedCert {α : Type} (P Q : Prop) (outA inB : α) : Prop :=
  P ∧ (outA = inB) ∧ Q

theorem chain_certs {α : Type} {P Q : Prop} {outA inB : α}
    (hP : P) (hBridge : outA = inB) (hQ : Q) :
    ChainedCert P Q outA inB :=
  ⟨hP, hBridge, hQ⟩

/-- Composes two dependent certificates `P outA` and `Q inB` joined by `outA = inB`,
    parameterizing both stage predicates over the shared interface value
    (callers remain responsible for instantiating non-vacuous predicates `P`, `Q`). -/
def ChainedCertDep {α : Type} (P Q : α → Prop) (outA inB : α) : Prop :=
  P outA ∧ (outA = inB) ∧ Q inB

theorem chain_certs_dep {α : Type} {P Q : α → Prop} {outA inB : α}
    (hP : P outA) (hBridge : outA = inB) (hQ : Q inB) :
    ChainedCertDep P Q outA inB :=
  ⟨hP, hBridge, hQ⟩

/-- Composes three sequential certificates `P → Q → R` across two interface equalities. -/
def ChainedCert3 {α β : Type} (P Q R : Prop) (outA inB : α) (outB inC : β) : Prop :=
  P ∧ (outA = inB) ∧ Q ∧ (outB = inC) ∧ R

theorem chain_certs3 {α β : Type} {P Q R : Prop} {outA inB : α} {outB inC : β}
    (hP : P) (hAB : outA = inB) (hQ : Q) (hBC : outB = inC) (hR : R) :
    ChainedCert3 P Q R outA inB outB inC :=
  ⟨hP, hAB, hQ, hBC, hR⟩

/-- Composes three dependent sequential certificates `P outA → Q inB outB → R inC`
    across two interface equalities `outA = inB` and `outB = inC`. -/
def ChainedCert3Dep {α β : Type}
    (P : α → Prop) (Q : α → β → Prop) (R : β → Prop)
    (outA inB : α) (outB inC : β) : Prop :=
  P outA ∧ (outA = inB) ∧ Q inB outB ∧ (outB = inC) ∧ R inC

theorem chain_certs3_dep {α β : Type}
    {P : α → Prop} {Q : α → β → Prop} {R : β → Prop}
    {outA inB : α} {outB inC : β}
    (hP : P outA) (hAB : outA = inB) (hQ : Q inB outB) (hBC : outB = inC) (hR : R inC) :
    ChainedCert3Dep P Q R outA inB outB inC :=
  ⟨hP, hAB, hQ, hBC, hR⟩

/-- Exact integer absolute-difference bound `|a - b| ≤ eps`. -/
def AbsErrLe (a b : Int) (eps : Nat) : Prop :=
  -(eps : Int) ≤ a - b ∧ a - b ≤ (eps : Int)

theorem absErrLe_iff_absDiffInt_le {a b : Int} {eps : Nat} :
    AbsErrLe a b eps ↔ absDiffInt a b ≤ (eps : Int) := by
  unfold AbsErrLe absDiffInt
  omega

/-- Additive error-budget composition (triangle inequality):
    `|a - b| ≤ eps1` and `|b - c| ≤ eps2` implies `|a - c| ≤ eps1 + eps2`. -/
theorem error_budget_add {a b c : Int} {eps1 eps2 : Nat}
    (h1 : AbsErrLe a b eps1) (h2 : AbsErrLe b c eps2) :
    AbsErrLe a c (eps1 + eps2) := by
  unfold AbsErrLe at h1 h2 ⊢
  constructor <;> omega

/-- Global `L`-Lipschitz continuity predicate for an integer function `f : Int → Int`. -/
def IsLipschitzInt (f : Int → Int) (L : Nat) : Prop :=
  ∀ a b : Int, ∀ eps : Nat, AbsErrLe a b eps → AbsErrLe (f a) (f b) (L * eps)

/-- Lipschitz error-budget propagation across two stages:
    if stage A has error `|x - xStar| ≤ eps1`,
    stage B's exact map `f : Int → Int` is globally `L`-Lipschitz (`IsLipschitzInt f L`),
    and stage B's computed output `y` has residual `|y - f x| ≤ eps2`,
    then end-to-end error satisfies `|y - f xStar| ≤ L * eps1 + eps2`. -/
theorem error_budget_lipschitz {f : Int → Int} {x xStar y : Int} {L eps1 eps2 : Nat}
    (hStageA : AbsErrLe x xStar eps1)
    (hLip : IsLipschitzInt f L)
    (hStageB : AbsErrLe y (f x) eps2) :
    AbsErrLe y (f xStar) (L * eps1 + eps2) := by
  have hprop := hLip x xStar eps1 hStageA
  have hsum := error_budget_add hStageB hprop
  unfold AbsErrLe at hsum ⊢
  constructor <;> omega

/-- Elementwise `L∞` error-budget chaining over exact-length `n`-dimensional integer vectors
    (rejects silent zero-padding). -/
def VecInfErrLe (n : Nat) (u v : List Int) (eps : Nat) : Prop :=
  u.length = n ∧ v.length = n ∧ ∀ i, i < n → AbsErrLe (vecGet u i) (vecGet v i) eps

theorem vec_error_budget_add {n : Nat} {u v w : List Int} {eps1 eps2 : Nat}
    (h1 : VecInfErrLe n u v eps1) (h2 : VecInfErrLe n v w eps2) :
    VecInfErrLe n u w (eps1 + eps2) :=
  ⟨h1.1, h2.2.1, fun i hi => error_budget_add (h1.2.2 i hi) (h2.2.2 i hi)⟩

end WorldFold.Compose
