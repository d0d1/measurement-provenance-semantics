import MeasurementProvenanceSemantics.Semantics

set_option autoImplicit false

namespace MeasurementProvenanceSemantics

/-
Status note for this file:

- B1 is stated as the fully quantified enclosure equality target.
- B2 is present as an abstract nondegenerate-interval theorem, with the concrete `unitInterval`
  witness retained as a corollary.
- B3 is present with its real `ts ≠ tb` side condition.
- B4 is present as the current honest package: a general signal-enclosure inclusion theorem,
  a retained concrete `unitInterval` package, and a general nondegenerate-background widening witness.

The declarations below are intended to be mechanically checkable in the current repo-local Lean setup.
-/

/--
Canonical same-token witness for the first proof target.
-/
def sameTokenCancellation (t : Token) (I : Interval) (d : Dimension) : Expr :=
  Expr.sub (.meas t I d) (.meas t I d)

/--
Canonical contrast witness for the next proof target.
-/
def distinctTokenCancellation (t₁ t₂ : Token) (I : Interval) (d : Dimension) : Expr :=
  Expr.sub (.meas t₁ I d) (.meas t₂ I d)

/--
Canonical shared-offset witness for subtraction.
-/
def sharedOffsetSubtraction
    (ts tb : Token) (Is Ib : Interval) (d : Dimension) : Expr :=
  Expr.sub (Expr.add (.meas ts Is d) (.meas tb Ib d)) (.meas tb Ib d)

/--
Canonical witness for the distinct-background widening pattern.
The simplest backup-core statement keeps the two background intervals equal and varies only token identity.
-/
def distinctBackgroundSubtraction
    (ts tb₁ tb₂ : Token) (Is Ib : Interval) (d : Dimension) : Expr :=
  Expr.sub (Expr.add (.meas ts Is d) (.meas tb₁ Ib d)) (.meas tb₂ Ib d)

/--
Concrete nondegenerate interval witness retained as the first explicit distinct-token contrast
example and as a supporting concrete instance for the B2/B4 theorem package.
-/
def unitInterval : Interval where
  lo := 0
  hi := 1
  h_le := by decide

/--
Current B1 milestone proposition.

This is the fully general same-token subtraction-collapse statement from the project plan.
In this file it is represented as a proposition alias plus a theorem term for easier progress tracking.
-/
def SameTokenSubtractionCollapseTarget : Prop :=
  ∀ t : Token, ∀ I : Interval, ∀ d : Dimension,
    Enclosure (sameTokenCancellation t I d) = Set.singleton 0

theorem same_token_subtraction_collapse :
    SameTokenSubtractionCollapseTarget := by
  intro t I d
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases hx with ⟨σ, _hσ, hEval⟩
    have hzero : σ t - σ t = 0 := Rat.sub_self
    have hx0 : x = 0 := by
      exact hEval.symm.trans hzero
    simpa [Set.singleton] using hx0
  · intro hx
    have hx0 : x = 0 := by
      simpa [Set.singleton] using hx
    subst x
    let σ : TokenEnv := fun u => if u = t then I.lo else 0
    refine ⟨σ, ?_, ?_⟩
    · dsimp [sameTokenCancellation, TokenConsistent]
      constructor <;> simpa [σ] using I.left_mem
    · change σ t - σ t = 0
      exact Rat.sub_self

theorem same_token_subtraction_collapse_at
    (t : Token) (I : Interval) (d : Dimension) :
    Enclosure (sameTokenCancellation t I d) = Set.singleton 0 :=
  same_token_subtraction_collapse t I d

theorem same_token_subtraction_licensed_to_exact_zero
    (t : Token) (I : Interval) (d : Dimension) :
    Licensed (sameTokenCancellation t I d) (.exact 0 d) := by
  intro x hx
  rw [same_token_subtraction_collapse_at t I d]
  rw [enclosure_exact (q := 0) (d := d)] at hx
  exact hx

/--
Abstract B2 witness: on any nondegenerate interval, distinct-token cancellation can realize the
nonzero endpoint gap `I.hi - I.lo`.
-/
theorem endpoint_gap_mem_distinct_token_cancellation
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (d : Dimension) :
    (I.hi - I.lo : Value) ∈ Enclosure (distinctTokenCancellation t₁ t₂ I d) := by
  let σ : TokenEnv := fun u => if u = t₁ then I.hi else if u = t₂ then I.lo else 0
  have h21 : t₂ ≠ t₁ := by
    intro hEq
    exact h hEq.symm
  refine ⟨σ, ?_, ?_⟩
  · dsimp [distinctTokenCancellation, TokenConsistent]
    constructor
    · simpa [σ] using I.right_mem
    · simpa [σ, h21] using I.left_mem
  · change σ t₁ - σ t₂ = I.hi - I.lo
    simp [σ, h21]

theorem distinct_token_subtraction_not_singleton_zero
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (hI : I.lo < I.hi) (d : Dimension) :
    Enclosure (distinctTokenCancellation t₁ t₂ I d) ≠ Set.singleton 0 := by
  intro hEq
  have hGap : (I.hi - I.lo : Value) ∈ Enclosure (distinctTokenCancellation t₁ t₂ I d) :=
    endpoint_gap_mem_distinct_token_cancellation h I d
  rw [hEq] at hGap
  have hGapEq : (I.hi - I.lo : Value) = 0 := by
    simpa [Set.singleton] using hGap
  have hPos : (0 : Rat) < I.hi - I.lo :=
    (Rat.lt_iff_sub_pos I.lo I.hi).mp hI
  have hNot : ¬ ((0 : Rat) < 0) := Rat.lt_irrefl
  exact hNot (hGapEq ▸ hPos)

/--
Concrete `[0,1]` corollary retained as a named witness theorem.
-/
theorem one_mem_distinct_token_cancellation
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (d : Dimension) :
    (1 : Value) ∈ Enclosure (distinctTokenCancellation t₁ t₂ unitInterval d) := by
  simpa [unitInterval, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] using
    (endpoint_gap_mem_distinct_token_cancellation h unitInterval d)

/--
Concrete `[0,1]` corollary of the abstract B2 theorem.
-/
theorem unitInterval_distinct_token_subtraction_not_singleton_zero
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (d : Dimension) :
    Enclosure (distinctTokenCancellation t₁ t₂ unitInterval d) ≠ Set.singleton 0 := by
  exact distinct_token_subtraction_not_singleton_zero h unitInterval (by decide) d

theorem distinct_token_subtraction_not_singleton_zero_at_unitInterval
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (d : Dimension) :
    Enclosure (distinctTokenCancellation t₁ t₂ unitInterval d) ≠ Set.singleton 0 :=
  unitInterval_distinct_token_subtraction_not_singleton_zero h d

/--
Shared-offset subtraction collapses back to the signal enclosure when the background token is
reused and kept distinct from the signal token.

The `ts ≠ tb` side condition is real rather than cosmetic: if the signal and background positions
share one token while carrying different interval declarations, the semantics is governed by the
interval intersection instead of plain cancellation.

So this theorem is the current B3 statement, not a placeholder for a stronger token-agnostic variant.
-/
theorem shared_offset_subtraction_collapse
    {ts tb : Token} (h : ts ≠ tb) (Is Ib : Interval) (d : Dimension) :
    Enclosure (sharedOffsetSubtraction ts tb Is Ib d) = Enclosure (.meas ts Is d) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases hx with ⟨σ, hσ, hEval⟩
    refine ⟨σ, hσ.1.1, ?_⟩
    change σ ts = x
    have hcancel : σ ts + σ tb - σ tb = σ ts := by
      calc
        σ ts + σ tb - σ tb = σ ts + (σ tb + -σ tb) := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc]
        _ = σ ts + 0 := by rw [Rat.add_neg_cancel]
        _ = σ ts := by rw [Rat.add_zero]
    exact hcancel.symm.trans hEval
  · intro hx
    rcases hx with ⟨σs, hσs, hsx⟩
    have hsx' : σs ts = x := by
      simpa [Expr.eval] using hsx
    let σ : TokenEnv := fun u => if u = tb then Ib.lo else if u = ts then σs ts else 0
    have htbts : tb ≠ ts := by
      intro hEq
      exact h hEq.symm
    refine ⟨σ, ?_, ?_⟩
    · dsimp [sharedOffsetSubtraction, TokenConsistent]
      constructor
      · constructor
        · simpa [σ, h] using hσs
        · simpa [σ] using Ib.left_mem
      · simpa [σ] using Ib.left_mem
    · change σ ts + σ tb - σ tb = x
      calc
        σ ts + σ tb - σ tb = σ ts + (σ tb + -σ tb) := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc]
        _ = σ ts + 0 := by rw [Rat.add_neg_cancel]
        _ = σ ts := by rw [Rat.add_zero]
        _ = σs ts := by simp [σ, h]
        _ = x := hsx'

theorem shared_offset_subtraction_licensed_to_signal
    {ts tb : Token} (h : ts ≠ tb) (Is Ib : Interval) (d : Dimension) :
    Licensed (sharedOffsetSubtraction ts tb Is Ib d) (.meas ts Is d) := by
  intro x hx
  rw [shared_offset_subtraction_collapse h Is Ib d]
  exact hx

/--
Concrete first B4 inclusion theorem: every signal value remains realizable after subtracting
a distinct-background term, provided the signal token stays distinct from both background tokens.
-/
theorem signal_enclosure_subset_distinct_background_subtraction
    {ts tb₁ tb₂ : Token} (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂)
    (Is Ib : Interval) (d : Dimension) :
    Enclosure (.meas ts Is d) ⊆
      Enclosure (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) := by
  intro x hx
  rcases hx with ⟨σs, hσs, hsx⟩
  have hsx' : σs ts = x := by
    simpa [Expr.eval] using hsx
  let σ : TokenEnv :=
    fun u => if u = tb₁ then Ib.lo else if u = tb₂ then Ib.lo else if u = ts then σs ts else 0
  refine ⟨σ, ?_, ?_⟩
  · dsimp [distinctBackgroundSubtraction, TokenConsistent]
    constructor
    · constructor
      · simpa [σ, hs₁, hs₂] using hσs
      · simpa [σ] using Ib.left_mem
    · simpa [σ] using Ib.left_mem
  · change σ ts + σ tb₁ - σ tb₂ = x
    calc
      σ ts + σ tb₁ - σ tb₂ = σs ts + Ib.lo - Ib.lo := by
        simp [σ, hs₁, hs₂]
      _ = σs ts + (Ib.lo + -Ib.lo) := by rw [Rat.sub_eq_add_neg, Rat.add_assoc]
      _ = σs ts + 0 := by rw [Rat.add_neg_cancel]
      _ = σs ts := by rw [Rat.add_zero]
      _ = x := hsx'

/--
Concrete widening witness for B4 on `[0, 1]`: the distinct-background expression can realize `2`.
-/
theorem two_mem_distinct_background_subtraction
    {ts tb₁ tb₂ : Token} (hs₂ : ts ≠ tb₂) (hb : tb₁ ≠ tb₂)
    (d : Dimension) :
    (2 : Value) ∈
      Enclosure (distinctBackgroundSubtraction ts tb₁ tb₂ unitInterval unitInterval d) := by
  let σ : TokenEnv :=
    fun u => if u = ts then 1 else if u = tb₁ then 1 else 0
  have hs₂' : tb₂ ≠ ts := by
    intro hEq
    exact hs₂ hEq.symm
  have hb' : tb₂ ≠ tb₁ := by
    intro hEq
    exact hb hEq.symm
  refine ⟨σ, ?_, ?_⟩
  · dsimp [distinctBackgroundSubtraction, TokenConsistent]
    constructor
    · constructor
      · simpa [σ, unitInterval] using unitInterval.right_mem
      · simpa [σ, hb', unitInterval] using unitInterval.right_mem
    · simpa [σ, hs₂', hb', unitInterval] using unitInterval.left_mem
  · change σ ts + σ tb₁ - σ tb₂ = 2
    calc
      σ ts + σ tb₁ - σ tb₂ = 1 + 1 - 0 := by
        simp [σ, hs₂', hb']
      _ = 2 := by native_decide

/--
The same `2` witness lies outside the plain signal enclosure on `[0, 1]`.
-/
theorem two_not_mem_signal_unitInterval
    (ts : Token) (d : Dimension) :
    (2 : Value) ∉ Enclosure (.meas ts unitInterval d) := by
  intro hTwo
  rcases hTwo with ⟨σ, hσ, hEval⟩
  have hLe : (2 : Value) ≤ 1 := by
    simpa [Expr.eval, unitInterval] using hEval ▸ hσ.2
  exact (by native_decide : ¬ ((2 : Value) ≤ 1)) hLe

/--
Concrete first B4 package in the proof-friendly shape recommended by the backup-core notes:
subset inclusion for the signal enclosure, plus an explicit widening witness outside that enclosure.
-/
theorem distinct_background_widening_unitInterval
    {ts tb₁ tb₂ : Token} (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂) (hb : tb₁ ≠ tb₂)
    (d : Dimension) :
    Enclosure (.meas ts unitInterval d) ⊆
        Enclosure (distinctBackgroundSubtraction ts tb₁ tb₂ unitInterval unitInterval d) ∧
      (2 : Value) ∈
        Enclosure (distinctBackgroundSubtraction ts tb₁ tb₂ unitInterval unitInterval d) ∧
      (2 : Value) ∉ Enclosure (.meas ts unitInterval d) := by
  constructor
  · exact signal_enclosure_subset_distinct_background_subtraction hs₁ hs₂ unitInterval unitInterval d
  constructor
  · exact two_mem_distinct_background_subtraction hs₂ hb d
  · exact two_not_mem_signal_unitInterval ts d

/--
General B4 widening witness: any nondegenerate background interval yields a realizable value outside
the plain signal enclosure.
-/
theorem distinct_background_widening_witness
    {ts tb₁ tb₂ : Token} (hs₁ : ts ≠ tb₁) (hs₂ : ts ≠ tb₂) (hb : tb₁ ≠ tb₂)
    (Is Ib : Interval) (hIb : Ib.lo < Ib.hi) (d : Dimension) :
    ∃ x,
      x ∈ Enclosure (distinctBackgroundSubtraction ts tb₁ tb₂ Is Ib d) ∧
      x ∉ Enclosure (.meas ts Is d) := by
  let x : Value := Is.hi + (Ib.hi - Ib.lo)
  refine ⟨x, ?_, ?_⟩
  · let σ : TokenEnv :=
      fun u => if u = ts then Is.hi else if u = tb₁ then Ib.hi else if u = tb₂ then Ib.lo else 0
    have hs₁' : tb₁ ≠ ts := by
      intro hEq
      exact hs₁ hEq.symm
    have hs₂' : tb₂ ≠ ts := by
      intro hEq
      exact hs₂ hEq.symm
    have hb' : tb₂ ≠ tb₁ := by
      intro hEq
      exact hb hEq.symm
    refine ⟨σ, ?_, ?_⟩
    · dsimp [distinctBackgroundSubtraction, TokenConsistent]
      constructor
      · constructor
        · simpa [σ, hs₁, hs₂] using Is.right_mem
        · simpa [σ, hs₁', hb'] using Ib.right_mem
      · simpa [σ, hs₂', hb'] using Ib.left_mem
    · change σ ts + σ tb₁ - σ tb₂ = x
      calc
        σ ts + σ tb₁ - σ tb₂ = Is.hi + Ib.hi - Ib.lo := by
          simp [σ, hs₁', hs₂', hb']
        _ = Is.hi + (Ib.hi + -Ib.lo) := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc]
        _ = Is.hi + (Ib.hi - Ib.lo) := by
          rw [Rat.sub_eq_add_neg]
        _ = x := by rfl
  · intro hx
    rcases hx with ⟨σ, hσ, hEval⟩
    have hGapPos : (0 : Value) < Ib.hi - Ib.lo :=
      (Rat.lt_iff_sub_pos Ib.lo Ib.hi).mp hIb
    have hAbove : Is.hi < x := by
      have hAdd : Is.hi + 0 < Is.hi + (Ib.hi - Ib.lo) :=
        (Rat.add_lt_add_left (c := Is.hi)).2 hGapPos
      rw [Rat.add_zero] at hAdd
      simpa [x] using hAdd
    have hEval' : σ ts = x := by
      simpa [Expr.eval] using hEval
    have hLe : x ≤ Is.hi := by
      rw [← hEval']
      exact hσ.2
    have hxCases : x < Is.hi ∨ x = Is.hi :=
      (Rat.le_iff_lt_or_eq).mp hLe
    cases hxCases with
    | inl hxLt =>
        have hxx : x < x := by
          calc
            x < Is.hi := hxLt
            _ < x := hAbove
        have hNot : ¬ x < x := Rat.lt_irrefl
        exact hNot hxx
    | inr hxEq =>
        have hhh : Is.hi < Is.hi := by
          have hAbove' := hAbove
          simp [x, hxEq] at hAbove'
        have hNot : ¬ Is.hi < Is.hi := Rat.lt_irrefl
        exact hNot hhh

end MeasurementProvenanceSemantics
