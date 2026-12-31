import WorldFold.Basic

/-!
  `WorldFold.Conservation` — Soundness theorems for
  Multi-Period Double-Entry Ledger / Discrete Flux Conservation:
  - Local per-period, per-account double-entry updates with sparse postings `(src, dst, amt)`
    and external flows `extFlow`,
  - Automatic internal-transfer skew-symmetry cancellation (`∑_i postingNet_i = 0`),
  - Universal sub-interval telescoping conservation:
    `∀ 0 ≤ t₁ ≤ t₂ ≤ T, ∑_i bal[t₂, i] - ∑_i bal[t₁, i] = ∑_{t ∈ [t₁, t₂)} ∑_i ext[t, i]`,
  - Net-zero external flow and closed-system invariant corollaries.

  Applicable to financial clearing/settlement ledgers, multi-echelon inventory,
  battery/grid energy balance, and discrete finite-volume flux conservation;
  domain-specific semantic mapping is the caller's responsibility.
-/

namespace WorldFold.Conservation

/-- Sparse double-entry transfer posting `(src, dst, amt)` moving `amt` from `src` to `dst`. -/
abbrev Posting := Nat × Nat × Int

/-- Net signed effect of a period's posting journal on account/cell `i`. -/
def postingNet (i : Nat) : List Posting → Int
  | [] => 0
  | (u, v, a) :: rest =>
      (if v = i then a else 0) - (if u = i then a else 0) + postingNet i rest

/-- Total system balance across all `n` accounts/cells at period `t`. -/
def totalBalance (n : Nat) (balances : List (List Int)) (t : Nat) : Int :=
  rangeSum n (fun i => matGet balances t i)

/-- Total external inflow/outflow across all `n` accounts/cells during period `t`. -/
def totalExtFlow (n : Nat) (extFlow : List (List Int)) (t : Nat) : Int :=
  rangeSum n (fun i => matGet extFlow t i)

/-- Genuine Multi-Period Double-Entry Conservation Specification (`Prop`):
    1. Exact matrix/vector shapes (`balances : (T + 1) × n`, `extFlow : T × n`, `postings : T`);
    2. All posting endpoints are in bounds `< n`;
    3. Local per-account transition `bal[t+1, i] - bal[t, i] = ext[t, i] + postingNet i postings[t]`;
    4. Per-period global conservation `totalBalance(t+1) - totalBalance(t) = totalExtFlow(t)`;
    5. Universal arbitrary-interval telescoping conservation over all `0 ≤ t₁ ≤ t₂ ≤ T`.

    Semantic boundary: this module certifies signed discrete flux/balance conservation — signed
    reversals (`amt < 0`), self-loops (`src = dst`, zero net effect), negative balances, and
    duplicate postings are permitted. Non-negative asset bounds, anti-replay, and application-level
    ledger constraints belong to caller specifications. -/
def LedgerConserved (n T : Nat) (balances extFlow : List (List Int))
    (postings : List (List Posting)) : Prop :=
  MatShape balances (T + 1) n ∧
  MatShape extFlow T n ∧
  VecShape postings T ∧
  (∀ t, t < T → ∀ u v a, (u, v, a) ∈ postings.getD t [] → u < n ∧ v < n) ∧
  (∀ t i, t < T → i < n →
    matGet balances (t + 1) i - matGet balances t i =
      matGet extFlow t i + postingNet i (postings.getD t [])) ∧
  (∀ t, t < T →
    totalBalance n balances (t + 1) - totalBalance n balances t = totalExtFlow n extFlow t) ∧
  (∀ t1 t2, t1 ≤ t2 → t2 ≤ T →
    totalBalance n balances t2 - totalBalance n balances t1 =
      rangeSum (t2 - t1) (fun k => totalExtFlow n extFlow (t1 + k)))

/-- Structural-recursion account-level transition check over synchronized row tails:
    eliminates `O(n²)` repeated `List.getD` indexing per period. -/
private def ledgerAccountSteps (idx : Nat) (ps : List Posting) :
    Nat → List Int → List Int → List Int → Bool
  | 0, [], [], [] => true
  | k + 1, b0 :: bs0, b1 :: bs1, e :: es =>
      decide (b1 - b0 = e + postingNet idx ps) &&
        ledgerAccountSteps (idx + 1) ps k bs0 bs1 es
  | _, _, _, _ => false

/-- Structural-recursion period-level check over synchronized `(balances, balances.tail, extFlow, postings)`:
    eliminates `O(nT² + Tn²)` matrix `List.getD` re-traversal; structural complexity is `O(T·n + n·P)`
    where `P = ∑_t |postings[t]|`. -/
private def ledgerPeriodSteps (n : Nat) :
    Nat → List (List Int) → List (List Int) → List (List Int) → List (List Posting) → Bool
  | 0, [_], [], [], [] => true
  | k + 1, r0 :: rs0, r1 :: rs1, er :: ers, ps :: pss =>
      ps.all (fun (u, v, _) => decide (u < n) && decide (v < n)) &&
      ledgerAccountSteps 0 ps n r0 r1 er &&
      ledgerPeriodSteps n k rs0 rs1 ers pss
  | _, _, _, _, _ => false

/-- Executable checker for local double-entry transitions with exact shape and endpoint bounds.
    Structural traversal complexity: `O(T·n + n·P)` where `P = ∑_t |postings[t]|`. -/
def ledgerConservedCheck (n T : Nat) (balances extFlow : List (List Int))
    (postings : List (List Posting)) : Bool :=
  matShapeCheck balances (T + 1) n &&
  matShapeCheck extFlow T n &&
  vecShapeCheck postings T &&
  ledgerPeriodSteps n T balances balances.tail extFlow postings

private theorem ledgerAccountSteps_sound (ps : List Posting) :
    ∀ (idx k : Nat) (b0 b1 e : List Int),
    ledgerAccountSteps idx ps k b0 b1 e = true →
    ∀ j, j < k →
      vecGet b1 j - vecGet b0 j = vecGet e j + postingNet (idx + j) ps
  | _, 0, [], [], [], _, _, hj => by omega
  | idx, k + 1, x0 :: xs0, x1 :: xs1, xe :: xes, h, j, hj => by
    unfold ledgerAccountSteps at h
    rw [Bool.and_eq_true] at h
    match j with
    | 0 =>
      simp only [vecGet, List.getD_cons_zero, Nat.add_zero]
      exact of_decide_eq_true h.1
    | j' + 1 =>
      simp only [vecGet, List.getD_cons_succ]
      have hih := ledgerAccountSteps_sound ps (idx + 1) k xs0 xs1 xes h.2 j' (by omega)
      have hidx : idx + 1 + j' = idx + (j' + 1) := by omega
      rw [hidx] at hih
      exact hih

private theorem ledgerPeriodSteps_sound (n : Nat) :
    ∀ (k : Nat) (b0 b1 ef : List (List Int)) (ps : List (List Posting)),
    ledgerPeriodSteps n k b0 b1 ef ps = true →
    (∀ t, t < k → ∀ u v a, (u, v, a) ∈ ps.getD t [] → u < n ∧ v < n) ∧
    (∀ t i, t < k → i < n →
      matGet b1 t i - matGet b0 t i = matGet ef t i + postingNet i (ps.getD t []))
  | 0, [_], [], [], [], _ =>
    ⟨fun _ ht => by omega, fun _ _ ht => by omega⟩
  | k + 1, r0 :: rs0, r1 :: rs1, er :: ers, p :: pss, h => by
    unfold ledgerPeriodSteps at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rcases ledgerPeriodSteps_sound n k rs0 rs1 ers pss h.2 with ⟨hihP, hihL⟩
    constructor
    · intro t ht u v a hmem
      match t with
      | 0 =>
        simp only [List.getD_cons_zero] at hmem
        have ha := List.all_eq_true.mp h.1.1 (u, v, a) hmem
        rw [Bool.and_eq_true] at ha
        exact ⟨of_decide_eq_true ha.1, of_decide_eq_true ha.2⟩
      | t' + 1 =>
        simp only [List.getD_cons_succ] at hmem
        exact hihP t' (by omega) u v a hmem
    · intro t i ht hi
      match t with
      | 0 =>
        have hloc := ledgerAccountSteps_sound p 0 n r0 r1 er h.1.2 i hi
        simp only [matGet, List.getD_cons_zero, Nat.zero_add] at hloc ⊢
        exact hloc
      | t' + 1 =>
        have hloc := hihL t' i (by omega) hi
        simp only [matGet, List.getD_cons_succ] at hloc ⊢
        exact hloc

private theorem rangeSum_indicator (n k : Nat) (a : Int) (hk : k < n) :
    rangeSum n (fun i => if k = i then a else 0) = a := by
  rw [rangeSum_single n k _ hk (fun i _ hne => by
    have hne' : k ≠ i := hne.symm
    simp only [hne', ↓reduceIte])]
  simp only [↓reduceIte]

private theorem rangeSum_postingNet_zero (n : Nat) :
    ∀ (ps : List Posting),
    (∀ u v a, (u, v, a) ∈ ps → u < n ∧ v < n) →
    rangeSum n (fun i => postingNet i ps) = 0
  | [], _ => rangeSum_zero n _ (fun _ _ => rfl)
  | (u, v, a) :: rest, hvalid => by
    have huv : u < n ∧ v < n := hvalid u v a (List.Mem.head _)
    have hrest : rangeSum n (fun i => postingNet i rest) = 0 :=
      rangeSum_postingNet_zero n rest (fun u' v' a' hm => hvalid u' v' a' (List.Mem.tail _ hm))
    have hsplit :
        rangeSum n (fun i => postingNet i ((u, v, a) :: rest)) =
        (rangeSum n (fun i => if v = i then a else 0) -
         rangeSum n (fun i => if u = i then a else 0)) +
        rangeSum n (fun i => postingNet i rest) := by
      have hstep : ∀ i, postingNet i ((u, v, a) :: rest) =
          ((if v = i then a else 0) - (if u = i then a else 0)) + postingNet i rest := fun _ => rfl
      rw [rangeSum_congr n _ _ (fun i _ => hstep i), rangeSum_add, rangeSum_sub]
    rw [hsplit, rangeSum_indicator n v a huv.2, rangeSum_indicator n u a huv.1, hrest]
    omega

private theorem telescoping_balance (n T : Nat) (balances extFlow : List (List Int))
    (hstep : ∀ t, t < T →
      totalBalance n balances (t + 1) - totalBalance n balances t = totalExtFlow n extFlow t) :
    ∀ (d t1 : Nat), t1 + d ≤ T →
      totalBalance n balances (t1 + d) - totalBalance n balances t1 =
        rangeSum d (fun k => totalExtFlow n extFlow (t1 + k))
  | 0, t1, _ => by
    simp only [Nat.add_zero, rangeSum]
    omega
  | d + 1, t1, hle => by
    have hih := telescoping_balance n T balances extFlow hstep d t1 (by omega)
    have hlast := hstep (t1 + d) (by omega)
    have hidx : t1 + (d + 1) = (t1 + d) + 1 := by omega
    rw [hidx]
    simp only [rangeSum]
    omega

/-- Soundness Theorem:
    `ledgerConservedCheck = true → LedgerConserved n T balances extFlow postings`. -/
theorem ledger_conserved_sound (n T : Nat) (balances extFlow : List (List Int))
    (postings : List (List Posting))
    (h : ledgerConservedCheck n T balances extFlow postings = true) :
    LedgerConserved n T balances extFlow postings := by
  unfold ledgerConservedCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hbalShape := matShape_sound balances (T + 1) n h.1.1.1
  have hextShape := matShape_sound extFlow T n h.1.1.2
  have hpostShape := vecShape_sound postings T h.1.2
  rcases ledgerPeriodSteps_sound n T balances balances.tail extFlow postings h.2 with
    ⟨hpostValid, hlocalTail⟩
  have hlocal : ∀ t i, t < T → i < n →
      matGet balances (t + 1) i - matGet balances t i =
        matGet extFlow t i + postingNet i (postings.getD t []) := by
    intro t i ht hi
    have hlt := hlocalTail t i ht hi
    match balances with
    | [] =>
      have hlen := hbalShape.1
      simp only [List.length_nil] at hlen
      omega
    | _ :: _ =>
      simp only [List.tail_cons, matGet, List.getD_cons_succ] at hlt ⊢
      exact hlt
  have hperiod : ∀ t, t < T →
      totalBalance n balances (t + 1) - totalBalance n balances t = totalExtFlow n extFlow t := by
    intro t ht
    unfold totalBalance totalExtFlow
    rw [← rangeSum_sub, rangeSum_congr n _ _ (fun i hi => hlocal t i ht hi),
        rangeSum_add, rangeSum_postingNet_zero n (postings.getD t []) (hpostValid t ht)]
    exact Int.add_zero _
  refine ⟨hbalShape, hextShape, hpostShape, hpostValid, hlocal, hperiod, ?_⟩
  intro t1 t2 h12 h2T
  have htel := telescoping_balance n T balances extFlow hperiod (t2 - t1) t1 (by omega)
  have heq : t1 + (t2 - t1) = t2 := by omega
  rw [heq] at htel
  exact htel

/-- Generalized net-zero external flow corollary: whenever net external flow vanishes in every
    period (`totalExtFlow n extFlow t = 0`), total system balance is invariant across all `t ≤ T`. -/
theorem ledger_net_zero_ext_invariant (n T : Nat) (balances extFlow : List (List Int))
    (postings : List (List Posting))
    (hcons : LedgerConserved n T balances extFlow postings)
    (hnetZero : ∀ t, t < T → totalExtFlow n extFlow t = 0) :
    ∀ t, t ≤ T → totalBalance n balances t = totalBalance n balances 0 := by
  intro t ht
  rcases hcons with ⟨_, _, _, _, _, _, htelAll⟩
  have htel := htelAll 0 t (Nat.zero_le t) ht
  have hzero : rangeSum (t - 0) (fun k => totalExtFlow n extFlow (0 + k)) = 0 := by
    apply rangeSum_zero
    intro k hk
    exact hnetZero (0 + k) (by omega)
  rw [hzero] at htel
  omega

/-- Closed-system conservation corollary: when all per-account external flows vanish (`extFlow = 0`),
    total system balance is strictly invariant across every period `t ≤ T`. -/
theorem ledger_closed_invariant (n T : Nat) (balances extFlow : List (List Int))
    (postings : List (List Posting))
    (hcons : LedgerConserved n T balances extFlow postings)
    (hclosed : ∀ t i, t < T → i < n → matGet extFlow t i = 0) :
    ∀ t, t ≤ T → totalBalance n balances t = totalBalance n balances 0 :=
  ledger_net_zero_ext_invariant n T balances extFlow postings hcons (fun t ht => by
    unfold totalExtFlow
    exact rangeSum_zero n _ (fun i hi => hclosed t i ht hi))

end WorldFold.Conservation
