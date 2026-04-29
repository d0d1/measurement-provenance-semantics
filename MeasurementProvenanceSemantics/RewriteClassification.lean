import MeasurementProvenanceSemantics.BlindComparatorTheorems

set_option autoImplicit false

namespace MeasurementProvenanceSemantics

/--
Rewrite classification over the current token-sensitive core.

The key split is:

- `RewritesTo`: one-directional claim tightening (`Enclosure e' ⊆ Enclosure e`);
- `Interchangeable`: two expressions warrant exactly the same enclosure;
- `OneWayOnly`: a rewrite is sound as a tightening, but not reversible.

This distinction captures how token-sensitive reuse can justify true
interchangeability in some patterns, while superficially similar
provenance-blind patterns support only one-way tightening.
-/
abbrev ClaimTightens (e e' : Expr) : Prop :=
  Licensed e e'

abbrev RewritesTo (e e' : Expr) : Prop :=
  ClaimTightens e e'

/--
Two expressions are interchangeable when they warrant exactly the same set of
exact outcomes under token-consistent realizations.
-/
def Interchangeable (e e' : Expr) : Prop :=
  Enclosure e = Enclosure e'

/--
`e ↝ e'` is one-way only when it is sound as a claim tightening but the reverse
rewrite would not be sound.
-/
def OneWayOnly (e e' : Expr) : Prop :=
  RewritesTo e e' ∧ ¬ RewritesTo e' e

theorem rewrites_refl (e : Expr) : RewritesTo e e := by
  intro x hx
  exact hx

theorem rewrites_trans {e₁ e₂ e₃ : Expr}
    (h₁₂ : RewritesTo e₁ e₂) (h₂₃ : RewritesTo e₂ e₃) :
    RewritesTo e₁ e₃ := by
  intro x hx
  exact h₁₂ (h₂₃ hx)

/--
Interchangeability is exactly mutual one-directional rewriting.
-/
theorem interchangeable_iff_rewrites_both {e e' : Expr} :
    Interchangeable e e' ↔ RewritesTo e e' ∧ RewritesTo e' e := by
  constructor
  · intro h
    constructor
    · intro x hx
      rw [← h] at hx
      exact hx
    · intro x hx
      rw [h] at hx
      exact hx
  · intro h
    exact Set.ext (fun x => ⟨fun hx => h.2 hx, fun hx => h.1 hx⟩)

theorem interchangeable_refl (e : Expr) : Interchangeable e e := by
  rfl

theorem interchangeable_symm {e e' : Expr} :
    Interchangeable e e' → Interchangeable e' e :=
  Eq.symm

theorem interchangeable_trans {e₁ e₂ e₃ : Expr} :
    Interchangeable e₁ e₂ → Interchangeable e₂ e₃ → Interchangeable e₁ e₃ :=
  Eq.trans

theorem rewrites_to_exact_iff_mem {e : Expr} {q : Value} {d : Dimension} :
    RewritesTo e (.exact q d) ↔ q ∈ Enclosure e := by
  constructor
  · intro hRewrite
    have hq : q ∈ Enclosure (.exact q d) := by
      rw [enclosure_exact (q := q) (d := d)]
      rfl
    exact hRewrite hq
  · intro hq
    intro x hx
    rw [enclosure_exact (q := q) (d := d)] at hx
    have hxq : x = q := hx
    subst x
    exact hq

theorem interchangeable_exact_iff_singleton {e : Expr} {q : Value} {d : Dimension} :
    Interchangeable e (.exact q d) ↔ Enclosure e = Set.singleton q := by
  constructor
  · intro hInterchangeable
    calc
      Enclosure e = Enclosure (.exact q d) := hInterchangeable
      _ = Set.singleton q := enclosure_exact (q := q) (d := d)
  · intro hSingleton
    calc
      Enclosure e = Set.singleton q := hSingleton
      _ = Enclosure (.exact q d) := (enclosure_exact (q := q) (d := d)).symm

theorem one_way_only_to_exact_iff_mem_and_nontrivial_witness
    {e : Expr} {q : Value} {d : Dimension} :
    OneWayOnly e (.exact q d) ↔
      q ∈ Enclosure e ∧ ∃ r, r ∈ Enclosure e ∧ r ≠ q := by
  classical
  constructor
  · intro hOneWay
    have hq : q ∈ Enclosure e :=
      (rewrites_to_exact_iff_mem (e := e) (q := q) (d := d)).mp hOneWay.1
    have hWitness :
        ∃ r, r ∈ Enclosure e ∧ r ∉ Enclosure (.exact q d) := by
      by_cases hExists : ∃ r, r ∈ Enclosure e ∧ r ∉ Enclosure (.exact q d)
      · exact hExists
      · have hReverse : RewritesTo (.exact q d) e := by
          intro r hr
          by_cases hrExact : r ∈ Enclosure (.exact q d)
          · exact hrExact
          · exact False.elim (hExists ⟨r, hr, hrExact⟩)
        exact False.elim (hOneWay.2 hReverse)
    rcases hWitness with ⟨r, hr, hrNotExact⟩
    rw [enclosure_exact (q := q) (d := d)] at hrNotExact
    have hrNe : r ≠ q := by
      simpa [Set.singleton] using hrNotExact
    exact ⟨hq, ⟨r, hr, hrNe⟩⟩
  · intro h
    rcases h with ⟨hq, r, hr, hrNe⟩
    constructor
    · exact (rewrites_to_exact_iff_mem (e := e) (q := q) (d := d)).mpr hq
    · intro hReverse
      have hrExact : r ∈ Enclosure (.exact q d) := hReverse hr
      rw [enclosure_exact (q := q) (d := d)] at hrExact
      exact hrNe hrExact

/--
Canonical exact denotation of an expression on the exact fragment.

Because exact expressions ignore token environments entirely, evaluating them at
the all-zero environment is just a convenient representative.
-/
def exactValue (e : Expr) : Value :=
  e.eval (fun _ => 0)

theorem tokenConsistent_of_isExact_true {e : Expr} (h : e.isExact = true) :
    (σ : TokenEnv) → TokenConsistent σ e := by
  induction e with
  | exact q d =>
      intro σ
      trivial
  | meas t I d =>
      cases h
  | add a b ihA ihB =>
      intro σ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      exact ⟨ihA hab.1 σ, ihB hab.2 σ⟩
  | sub a b ihA ihB =>
      intro σ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      exact ⟨ihA hab.1 σ, ihB hab.2 σ⟩
  | mul a b ihA ihB =>
      intro σ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      exact ⟨ihA hab.1 σ, ihB hab.2 σ⟩
  | div a b ihA ihB =>
      intro σ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      exact ⟨ihA hab.1 σ, ihB hab.2 σ⟩
  | neg a ih =>
      intro σ
      exact ih (by simpa [Expr.isExact] using h) σ

theorem eval_eq_of_isExact_true {e : Expr} (h : e.isExact = true) :
    (σ τ : TokenEnv) → e.eval σ = e.eval τ := by
  induction e with
  | exact q d =>
      intro σ τ
      rfl
  | meas t I d =>
      cases h
  | add a b ihA ihB =>
      intro σ τ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      dsimp [Expr.eval]
      rw [ihA hab.1 σ τ, ihB hab.2 σ τ]
  | sub a b ihA ihB =>
      intro σ τ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      dsimp [Expr.eval]
      rw [ihA hab.1 σ τ, ihB hab.2 σ τ]
  | mul a b ihA ihB =>
      intro σ τ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      dsimp [Expr.eval]
      rw [ihA hab.1 σ τ, ihB hab.2 σ τ]
  | div a b ihA ihB =>
      intro σ τ
      have hab : a.isExact = true ∧ b.isExact = true := by
        simpa [Expr.isExact] using h
      dsimp [Expr.eval]
      rw [ihA hab.1 σ τ, ihB hab.2 σ τ]
  | neg a ih =>
      intro σ τ
      simpa [Expr.eval] using congrArg Neg.neg (ih (by simpa [Expr.isExact] using h) σ τ)

theorem enclosure_eq_singleton_exactValue {e : Expr} (h : e.isExact = true) :
    Enclosure e = Set.singleton (exactValue e) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases hx with ⟨σ, _hσ, hEval⟩
    have hValue : e.eval σ = exactValue e :=
      eval_eq_of_isExact_true h σ (fun _ => 0)
    have hxExact : x = exactValue e := by
      exact hEval.symm.trans hValue
    simpa [Set.singleton] using hxExact
  · intro hx
    have hxExact : x = exactValue e := by
      simpa [Set.singleton] using hx
    subst x
    refine ⟨fun _ => 0, tokenConsistent_of_isExact_true h (fun _ => 0), rfl⟩

/--
On the exact fragment, one-way rewriting collapses to equality of exact
denotations.
-/
theorem rewrites_exact_iff_exactValue_eq {e e' : Expr}
    (he : e.isExact = true) (he' : e'.isExact = true) :
    RewritesTo e e' ↔ exactValue e = exactValue e' := by
  change Enclosure e' ⊆ Enclosure e ↔ exactValue e = exactValue e'
  rw [show Enclosure e = Set.singleton (exactValue e) from enclosure_eq_singleton_exactValue he]
  rw [show Enclosure e' = Set.singleton (exactValue e') from enclosure_eq_singleton_exactValue he']
  constructor
  · intro hRewrite
    have hmem : exactValue e' ∈ Set.singleton (exactValue e) := by
      exact hRewrite (by rfl)
    have hEq' : exactValue e' = exactValue e := hmem
    exact hEq'.symm
  · intro hEq
    intro x hx
    have hxExact : x = exactValue e' := by
      simpa [Set.singleton] using hx
    subst x
    simpa [Set.singleton, hEq]

/--
On the exact fragment, interchangeability is exactly equality of exact
denotations.
-/
theorem interchangeable_exact_iff_exactValue_eq {e e' : Expr}
    (he : e.isExact = true) (he' : e'.isExact = true) :
    Interchangeable e e' ↔ exactValue e = exactValue e' := by
  constructor
  · intro hInterchangeable
    have hBoth :=
      (interchangeable_iff_rewrites_both (e := e) (e' := e')).mp hInterchangeable
    exact (rewrites_exact_iff_exactValue_eq he he').mp hBoth.1
  · intro hEq
    apply (interchangeable_iff_rewrites_both (e := e) (e' := e')).mpr
    constructor
    · exact (rewrites_exact_iff_exactValue_eq he he').mpr hEq
    · exact (rewrites_exact_iff_exactValue_eq he' he).mpr hEq.symm

theorem exact_expressions_not_one_way_only {e e' : Expr}
    (he : e.isExact = true) (he' : e'.isExact = true) :
    ¬ OneWayOnly e e' := by
  intro hOneWay
  have hEq : exactValue e = exactValue e' :=
    (rewrites_exact_iff_exactValue_eq he he').mp hOneWay.1
  have hReverse : RewritesTo e' e :=
    (rewrites_exact_iff_exactValue_eq he' he).mpr hEq.symm
  exact hOneWay.2 hReverse

/--
Concrete positive interval used for the quotient variant `x / x`.
-/
def oneTwoInterval : Interval where
  lo := 1
  hi := 2
  h_le := by decide

/--
Same-token quotient witness for the `x / x` variant.
-/
def sameTokenDivision (t : Token) (I : Interval) (d : Dimension) : Expr :=
  Expr.div (.meas t I d) (.meas t I d)

/--
Distinct-token quotient witness for the `x₁ / x₂` variant.
-/
def distinctTokenDivision (t₁ t₂ : Token) (I : Interval) (d : Dimension) : Expr :=
  Expr.div (.meas t₁ I d) (.meas t₂ I d)

/--
Any distinct-token cancellation can still realize the exact value `0`, so the
rewrite to exact zero is sound as a one-way claim tightening.
-/
theorem zero_mem_distinct_token_cancellation
    (t₁ t₂ : Token) (I : Interval) (d : Dimension) :
    (0 : Value) ∈ Enclosure (distinctTokenCancellation t₁ t₂ I d) := by
  let σ : TokenEnv := fun _ => I.lo
  refine ⟨σ, ?_, ?_⟩
  · dsimp [distinctTokenCancellation, TokenConsistent]
    constructor <;> simpa [σ] using I.left_mem
  · change σ t₁ - σ t₂ = 0
    have hzero : I.lo - I.lo = 0 := Rat.sub_self
    simpa [σ] using hzero

/--
Reusing the same measurement token in `x - x` makes the expression genuinely
interchangeable with exact zero.
-/
theorem same_token_subtraction_rewrites_to_exact_zero
    (t : Token) (I : Interval) (d : Dimension) :
    RewritesTo (sameTokenCancellation t I d) (.exact 0 d) :=
  same_token_subtraction_licensed_to_exact_zero t I d

theorem same_token_subtraction_interchangeable_exact_zero
    (t : Token) (I : Interval) (d : Dimension) :
    Interchangeable (sameTokenCancellation t I d) (.exact 0 d) := by
  calc
    Enclosure (sameTokenCancellation t I d) = Set.singleton 0 :=
      same_token_subtraction_collapse t I d
    _ = Enclosure (.exact 0 d) :=
      (enclosure_exact (q := 0) (d := d)).symm

/--
Distinct-token cancellation still tightens to exact zero, but only in one
direction.
-/
theorem distinct_token_subtraction_rewrites_to_exact_zero
    (t₁ t₂ : Token) (I : Interval) (d : Dimension) :
    RewritesTo (distinctTokenCancellation t₁ t₂ I d) (.exact 0 d) := by
  intro x hx
  rw [enclosure_exact (q := 0) (d := d)] at hx
  have hx0 : x = 0 := by
    simpa [Set.singleton] using hx
  subst x
  exact zero_mem_distinct_token_cancellation t₁ t₂ I d

theorem exact_zero_not_rewrites_to_distinct_token_subtraction
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (hI : I.lo < I.hi) (d : Dimension) :
    ¬ RewritesTo (.exact 0 d) (distinctTokenCancellation t₁ t₂ I d) := by
  intro hRewrite
  change Enclosure (distinctTokenCancellation t₁ t₂ I d) ⊆ Enclosure (.exact 0 d) at hRewrite
  rw [enclosure_exact (q := 0) (d := d)] at hRewrite
  have hGap :
      (I.hi - I.lo : Value) ∈ Enclosure (distinctTokenCancellation t₁ t₂ I d) :=
    endpoint_gap_mem_distinct_token_cancellation h I d
  have hGapEq : (I.hi - I.lo : Value) = 0 := by
    simpa [Set.singleton] using hRewrite hGap
  exact I.endpoints_sub_ne_zero hI hGapEq

theorem distinct_token_subtraction_not_interchangeable_exact_zero
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (hI : I.lo < I.hi) (d : Dimension) :
    ¬ Interchangeable (distinctTokenCancellation t₁ t₂ I d) (.exact 0 d) := by
  intro hInterchangeable
  have hBoth :=
    (interchangeable_iff_rewrites_both
      (e := distinctTokenCancellation t₁ t₂ I d) (e' := .exact 0 d)).mp hInterchangeable
  exact exact_zero_not_rewrites_to_distinct_token_subtraction h I hI d hBoth.2

theorem distinct_token_subtraction_one_way_only_to_exact_zero
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (hI : I.lo < I.hi) (d : Dimension) :
    OneWayOnly (distinctTokenCancellation t₁ t₂ I d) (.exact 0 d) := by
  constructor
  · exact distinct_token_subtraction_rewrites_to_exact_zero t₁ t₂ I d
  · exact exact_zero_not_rewrites_to_distinct_token_subtraction h I hI d

/--
Shared-offset subtraction is genuinely interchangeable with the plain signal
expression when the background token is actually reused.
-/
theorem shared_offset_subtraction_rewrites_to_signal
    {ts tb : Token} (h : ts ≠ tb) (Is Ib : Interval) (d : Dimension) :
    RewritesTo (sharedOffsetSubtraction ts tb Is Ib d) (.meas ts Is d) :=
  shared_offset_subtraction_licensed_to_signal h Is Ib d

theorem shared_offset_subtraction_interchangeable_signal
    {ts tb : Token} (h : ts ≠ tb) (Is Ib : Interval) (d : Dimension) :
    Interchangeable (sharedOffsetSubtraction ts tb Is Ib d) (.meas ts Is d) :=
  shared_offset_subtraction_collapse h Is Ib d

/--
Even when distinct background tokens widen the source enclosure, the current
one-directional rewrite layer still licenses the tightening rewrite to the
plain signal enclosure.

The rewrite is sound as one-way tightening, but not as interchangeability.
-/
theorem distinct_background_subtraction_rewrites_to_signal
    {ts tb₁ tb₂ : Token} (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂)
    (Is Ib : Interval) (d : Dimension) :
    RewritesTo (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) (.meas ts Is d) :=
  signal_enclosure_subset_distinct_background_subtraction hs₁ hs₂ Is Ib d

theorem signal_not_rewrites_to_distinct_background_subtraction
    {ts tb₁ tb₂ : Token} (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂) (hb : tb₁ ≠ tb₂)
    (Is Ib : Interval) (hIb : Ib.lo < Ib.hi) (d : Dimension) :
    ¬ RewritesTo (.meas ts Is d) (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) := by
  intro hRewrite
  rcases distinct_background_widening_witness hs₁ hs₂ hb Is Ib hIb d with
    ⟨x, hxDistinct, hxNotSignal⟩
  exact hxNotSignal (hRewrite hxDistinct)

theorem distinct_background_subtraction_not_interchangeable_signal
    {ts tb₁ tb₂ : Token} (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂) (hb : tb₁ ≠ tb₂)
    (Is Ib : Interval) (hIb : Ib.lo < Ib.hi) (d : Dimension) :
    ¬ Interchangeable (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) (.meas ts Is d) := by
  intro hInterchangeable
  have hBoth :=
    (interchangeable_iff_rewrites_both
      (e := distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) (e' := .meas ts Is d)).mp
      hInterchangeable
  exact signal_not_rewrites_to_distinct_background_subtraction hs₁ hs₂ hb Is Ib hIb d hBoth.2

theorem distinct_background_subtraction_one_way_only_to_signal
    {ts tb₁ tb₂ : Token} (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂) (hb : tb₁ ≠ tb₂)
    (Is Ib : Interval) (hIb : Ib.lo < Ib.hi) (d : Dimension) :
    OneWayOnly (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) (.meas ts Is d) := by
  constructor
  · exact distinct_background_subtraction_rewrites_to_signal hs₁ hs₂ Is Ib d
  · exact signal_not_rewrites_to_distinct_background_subtraction hs₁ hs₂ hb Is Ib hIb d

theorem same_token_division_collapse_positive
    (t : Token) (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) :
    Enclosure (sameTokenDivision t I d) = Set.singleton 1 := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases hx with ⟨σ, hσ, hEval⟩
    have hLower : (I.lo : Value) ≤ σ t := by
      simpa [sameTokenDivision] using hσ.1.1
    have hNonzero : σ t ≠ 0 := by
      intro hZero
      rw [hZero] at hLower
      have hLoEqZero : I.lo = 0 := Rat.le_antisymm hLower (Rat.le_of_lt hPos)
      exact (Rat.ne_of_gt hPos) hLoEqZero
    change σ t / σ t = x at hEval
    have hOne : σ t / σ t = (1 : Value) := by
      rw [Rat.div_def, Rat.mul_inv_cancel _ hNonzero]
    have hxOne : x = 1 := by
      exact hEval.symm.trans hOne
    simpa [Set.singleton] using hxOne
  · intro hx
    have hxOne : x = 1 := by
      simpa [Set.singleton] using hx
    subst x
    let σ : TokenEnv := fun _ => I.lo
    refine ⟨σ, ?_, ?_⟩
    · dsimp [sameTokenDivision, TokenConsistent]
      constructor <;> simpa [σ] using I.left_mem
    · change σ t / σ t = 1
      have hNonzero : σ t ≠ 0 := by
        intro hZero
        exact (Rat.ne_of_gt hPos) (by simpa [σ] using hZero)
      rw [Rat.div_def, Rat.mul_inv_cancel _ hNonzero]

theorem same_token_division_rewrites_to_exact_one_positive
    (t : Token) (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) :
    RewritesTo (sameTokenDivision t I d) (.exact 1 d) := by
  rw [rewrites_to_exact_iff_mem]
  rw [same_token_division_collapse_positive t I d hPos]
  rfl

theorem same_token_division_interchangeable_exact_one_positive
    (t : Token) (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) :
    Interchangeable (sameTokenDivision t I d) (.exact 1 d) := by
  rw [interchangeable_exact_iff_singleton]
  exact same_token_division_collapse_positive t I d hPos

theorem one_mem_distinct_token_division_positive
    (t₁ t₂ : Token) (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) :
    (1 : Value) ∈ Enclosure (distinctTokenDivision t₁ t₂ I d) := by
  let σ : TokenEnv := fun _ => I.lo
  refine ⟨σ, ?_, ?_⟩
  · dsimp [distinctTokenDivision, TokenConsistent]
    constructor <;> simpa [σ] using I.left_mem
  · change σ t₁ / σ t₂ = 1
    have hNonzero : σ t₂ ≠ 0 := by
      intro hZero
      exact (Rat.ne_of_gt hPos) (by simpa [σ] using hZero)
    rw [Rat.div_def, Rat.mul_inv_cancel _ hNonzero]

theorem endpoint_ratio_mem_distinct_token_division
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (d : Dimension) :
    (I.hi / I.lo : Value) ∈ Enclosure (distinctTokenDivision t₁ t₂ I d) := by
  let σ : TokenEnv := fun u => if u = t₁ then I.hi else if u = t₂ then I.lo else I.lo
  have h21 : t₂ ≠ t₁ := by
    intro hEq
    exact h hEq.symm
  refine ⟨σ, ?_, ?_⟩
  · dsimp [distinctTokenDivision, TokenConsistent]
    constructor
    · simpa [σ] using I.right_mem
    · simpa [σ, h21] using I.left_mem
  · change σ t₁ / σ t₂ = I.hi / I.lo
    simp [σ, h21]

theorem endpoint_ratio_ne_one_positive
    (I : Interval) (hPos : (0 : Value) < I.lo) (hI : I.lo < I.hi) :
    (I.hi / I.lo : Value) ≠ 1 := by
  have hLoNonzero : (I.lo : Value) ≠ 0 := Rat.ne_of_gt hPos
  intro hEq
  have hMul : (I.hi / I.lo : Value) * I.lo = I.hi := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (I.lo⁻¹) I.lo, Rat.mul_inv_cancel _ hLoNonzero]
    simp
  have hEq' : I.hi = I.lo := by
    calc
      I.hi = (I.hi / I.lo) * I.lo := by
        symm
        exact hMul
      _ = 1 * I.lo := by rw [hEq]
      _ = I.lo := by simp
  have hNot : ¬ I.lo < I.lo := Rat.lt_irrefl
  exact hNot (hEq' ▸ hI)

theorem distinct_token_division_rewrites_to_exact_one_positive
    (t₁ t₂ : Token) (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) :
    RewritesTo (distinctTokenDivision t₁ t₂ I d) (.exact 1 d) := by
  rw [rewrites_to_exact_iff_mem]
  exact one_mem_distinct_token_division_positive t₁ t₂ I d hPos

theorem exact_one_not_rewrites_to_distinct_token_division_positive
    {t₁ t₂ : Token} (h : t₁ ≠ t₂)
    (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) (hI : I.lo < I.hi) :
    ¬ RewritesTo (.exact 1 d) (distinctTokenDivision t₁ t₂ I d) := by
  intro hRewrite
  change Enclosure (distinctTokenDivision t₁ t₂ I d) ⊆ Enclosure (.exact 1 d) at hRewrite
  rw [enclosure_exact (q := 1) (d := d)] at hRewrite
  have hRatio : (I.hi / I.lo : Value) ∈ Enclosure (distinctTokenDivision t₁ t₂ I d) :=
    endpoint_ratio_mem_distinct_token_division h I d
  have hBad : (I.hi / I.lo : Value) = 1 := hRewrite hRatio
  exact endpoint_ratio_ne_one_positive I hPos hI hBad

theorem distinct_token_division_one_way_only_to_exact_one_positive
    {t₁ t₂ : Token} (h : t₁ ≠ t₂)
    (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) (hI : I.lo < I.hi) :
    OneWayOnly (distinctTokenDivision t₁ t₂ I d) (.exact 1 d) := by
  constructor
  · exact distinct_token_division_rewrites_to_exact_one_positive t₁ t₂ I d hPos
  · exact exact_one_not_rewrites_to_distinct_token_division_positive h I d hPos hI

/--
On the concrete interval `[1, 2]`, same-token division collapses to the exact
value `1`.
-/
theorem same_token_division_collapse_oneTwo
    (t : Token) (d : Dimension) :
    Enclosure (sameTokenDivision t oneTwoInterval d) = Set.singleton 1 := by
  exact same_token_division_collapse_positive t oneTwoInterval d (by native_decide)

theorem same_token_division_rewrites_to_exact_one
    (t : Token) (d : Dimension) :
    RewritesTo (sameTokenDivision t oneTwoInterval d) (.exact 1 d) := by
  exact same_token_division_rewrites_to_exact_one_positive t oneTwoInterval d (by native_decide)

theorem same_token_division_interchangeable_exact_one
    (t : Token) (d : Dimension) :
    Interchangeable (sameTokenDivision t oneTwoInterval d) (.exact 1 d) := by
  exact same_token_division_interchangeable_exact_one_positive t oneTwoInterval d (by native_decide)

/--
The distinct-token quotient still realizes the exact value `1`, so rewriting to
`1` is sound as a one-way tightening.
-/
theorem one_mem_distinct_token_division_oneTwo
    (t₁ t₂ : Token) (d : Dimension) :
    (1 : Value) ∈ Enclosure (distinctTokenDivision t₁ t₂ oneTwoInterval d) := by
  exact one_mem_distinct_token_division_positive t₁ t₂ oneTwoInterval d (by native_decide)

/--
The same distinct-token quotient can also realize `2`, witnessing that it is
not interchangeable with exact `1`.
-/
theorem two_mem_distinct_token_division_oneTwo
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (d : Dimension) :
    (2 : Value) ∈ Enclosure (distinctTokenDivision t₁ t₂ oneTwoInterval d) := by
  let σ : TokenEnv := fun u => if u = t₁ then 2 else if u = t₂ then 1 else 1
  have h21 : t₂ ≠ t₁ := by
    intro hEq
    exact h hEq.symm
  refine ⟨σ, ?_, ?_⟩
  · dsimp [distinctTokenDivision, TokenConsistent]
    constructor
    · simpa [σ, oneTwoInterval] using oneTwoInterval.right_mem
    · simpa [σ, h21, oneTwoInterval] using oneTwoInterval.left_mem
  · change σ t₁ / σ t₂ = 2
    calc
      σ t₁ / σ t₂ = 2 / 1 := by
        simp [σ, h21]
      _ = 2 := by native_decide

theorem distinct_token_division_rewrites_to_exact_one
    (t₁ t₂ : Token) (d : Dimension) :
    RewritesTo (distinctTokenDivision t₁ t₂ oneTwoInterval d) (.exact 1 d) := by
  exact distinct_token_division_rewrites_to_exact_one_positive
    t₁ t₂ oneTwoInterval d (by native_decide)

theorem exact_one_not_rewrites_to_distinct_token_division_oneTwo
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (d : Dimension) :
    ¬ RewritesTo (.exact 1 d) (distinctTokenDivision t₁ t₂ oneTwoInterval d) := by
  exact exact_one_not_rewrites_to_distinct_token_division_positive
    h oneTwoInterval d (by native_decide) (by native_decide)

theorem distinct_token_division_one_way_only_to_exact_one
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (d : Dimension) :
    OneWayOnly (distinctTokenDivision t₁ t₂ oneTwoInterval d) (.exact 1 d) := by
  exact distinct_token_division_one_way_only_to_exact_one_positive
    h oneTwoInterval d (by native_decide) (by native_decide)

/--
The shared-offset and distinct-background examples collapse to the same
provenance-blind syntax once token identity is erased.
-/
theorem forgetTokens_sharedOffsetSubtraction_eq_distinctBackgroundSubtraction
    (ts tb tb₁ tb₂ : Token) (Is Ib : Interval) (d : Dimension) :
    forgetTokens (sharedOffsetSubtraction ts tb Is Ib d) =
      forgetTokens (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) := by
  rfl

theorem blind_enclosure_sharedOffsetSubtraction_eq_distinctBackgroundSubtraction
    (ts tb tb₁ tb₂ : Token) (Is Ib : Interval) (d : Dimension) :
    BlindEnclosure (forgetTokens (sharedOffsetSubtraction ts tb Is Ib d)) =
      BlindEnclosure (forgetTokens (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d)) := by
  rw [forgetTokens_sharedOffsetSubtraction_eq_distinctBackgroundSubtraction ts tb tb₁ tb₂ Is Ib d]

/--
Blindly identical cancellation patterns can land in different rewrite classes:
same-token cancellation is an interchangeability theorem, while the
distinct-token lookalike is only one-way.
-/
theorem blind_cancellation_patterns_agree_but_rewrite_classes_differ
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (hI : I.lo < I.hi) (d : Dimension) :
    BlindEnclosure (forgetTokens (sameTokenCancellation t₁ I d)) =
        BlindEnclosure (forgetTokens (distinctTokenCancellation t₁ t₂ I d)) ∧
      Interchangeable (sameTokenCancellation t₁ I d) (.exact 0 d) ∧
      OneWayOnly (distinctTokenCancellation t₁ t₂ I d) (.exact 0 d) := by
  constructor
  · exact blind_enclosure_sameTokenCancellation_eq_distinctTokenCancellation t₁ t₁ t₂ I d
  constructor
  · exact same_token_subtraction_interchangeable_exact_zero t₁ I d
  · exact distinct_token_subtraction_one_way_only_to_exact_zero h I hI d

/--
The same provenance-blind collapse happens for background subtraction: the
shared-token version is interchangeable with the signal, while the distinct
background lookalike is only one-way.
-/
theorem blind_background_patterns_agree_but_rewrite_classes_differ
    {ts tb tb₁ tb₂ : Token} (hShared : ts ≠ tb) (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂)
    (hb : tb₁ ≠ tb₂) (Is Ib : Interval) (hIb : Ib.lo < Ib.hi) (d : Dimension) :
    BlindEnclosure (forgetTokens (sharedOffsetSubtraction ts tb Is Ib d)) =
        BlindEnclosure (forgetTokens (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d)) ∧
      Interchangeable (sharedOffsetSubtraction ts tb Is Ib d) (.meas ts Is d) ∧
      OneWayOnly (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) (.meas ts Is d) := by
  constructor
  · exact blind_enclosure_sharedOffsetSubtraction_eq_distinctBackgroundSubtraction
      ts tb tb₁ tb₂ Is Ib d
  constructor
  · exact shared_offset_subtraction_interchangeable_signal hShared Is Ib d
  · exact distinct_background_subtraction_one_way_only_to_signal hs₁ hs₂ hb Is Ib hIb d

/--
The quotient variant also collapses under token erasure while landing in
different rewrite classes.
-/
theorem forgetTokens_sameTokenDivision_eq_distinctTokenDivision
    (t t₁ t₂ : Token) (I : Interval) (d : Dimension) :
    forgetTokens (sameTokenDivision t I d) =
      forgetTokens (distinctTokenDivision t₁ t₂ I d) := by
  rfl

theorem blind_enclosure_sameTokenDivision_eq_distinctTokenDivision
    (t t₁ t₂ : Token) (I : Interval) (d : Dimension) :
    BlindEnclosure (forgetTokens (sameTokenDivision t I d)) =
      BlindEnclosure (forgetTokens (distinctTokenDivision t₁ t₂ I d)) := by
  rw [forgetTokens_sameTokenDivision_eq_distinctTokenDivision t t₁ t₂ I d]

theorem blind_division_patterns_agree_but_rewrite_classes_differ
    {t₁ t₂ : Token} (h : t₁ ≠ t₂)
    (I : Interval) (d : Dimension) (hPos : (0 : Value) < I.lo) (hI : I.lo < I.hi) :
    BlindEnclosure (forgetTokens (sameTokenDivision t₁ I d)) =
        BlindEnclosure (forgetTokens (distinctTokenDivision t₁ t₂ I d)) ∧
      Interchangeable (sameTokenDivision t₁ I d) (.exact 1 d) ∧
      OneWayOnly (distinctTokenDivision t₁ t₂ I d) (.exact 1 d) := by
  constructor
  · exact blind_enclosure_sameTokenDivision_eq_distinctTokenDivision t₁ t₁ t₂ I d
  constructor
  · exact same_token_division_interchangeable_exact_one_positive t₁ I d hPos
  · exact distinct_token_division_one_way_only_to_exact_one_positive h I d hPos hI

end MeasurementProvenanceSemantics
