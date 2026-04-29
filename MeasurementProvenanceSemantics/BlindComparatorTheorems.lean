import MeasurementProvenanceSemantics.BlindComparator
import MeasurementProvenanceSemantics.CoreTheorems

set_option autoImplicit false

namespace MeasurementProvenanceSemantics

/--
The canonical B1 and B2 cancellation witnesses collapse to the same provenance-blind syntax once
explicit token identity is erased.
-/
theorem forgetTokens_sameTokenCancellation_eq_distinctTokenCancellation
    (t t₁ t₂ : Token) (I : Interval) (d : Dimension) :
    forgetTokens (sameTokenCancellation t I d) =
      forgetTokens (distinctTokenCancellation t₁ t₂ I d) := by
  rfl

/--
Accordingly, the provenance-blind comparator assigns the same blind enclosure to the two canonical
cancellation witnesses.
-/
theorem blind_enclosure_sameTokenCancellation_eq_distinctTokenCancellation
    (t t₁ t₂ : Token) (I : Interval) (d : Dimension) :
    BlindEnclosure (forgetTokens (sameTokenCancellation t I d)) =
      BlindEnclosure (forgetTokens (distinctTokenCancellation t₁ t₂ I d)) := by
  rw [forgetTokens_sameTokenCancellation_eq_distinctTokenCancellation t t₁ t₂ I d]

/--
The cancellation pair therefore witnesses that provenance-blind summaries are too coarse to
recover the token-sensitive enclosure semantics.
-/
theorem blind_comparator_insufficient_for_cancellation
    {t₁ t₂ : Token} (h : t₁ ≠ t₂) (I : Interval) (hI : I.lo < I.hi) (d : Dimension) :
    ∃ e₁ e₂ : Expr,
      BlindEnclosure (forgetTokens e₁) = BlindEnclosure (forgetTokens e₂) ∧
      Enclosure e₁ ≠ Enclosure e₂ := by
  refine ⟨sameTokenCancellation t₁ I d, distinctTokenCancellation t₁ t₂ I d, ?_⟩
  constructor
  · exact blind_enclosure_sameTokenCancellation_eq_distinctTokenCancellation t₁ t₁ t₂ I d
  · intro hEq
    have hDistinctZero :
        Enclosure (distinctTokenCancellation t₁ t₂ I d) = Set.singleton 0 := by
      calc
        Enclosure (distinctTokenCancellation t₁ t₂ I d)
            = Enclosure (sameTokenCancellation t₁ I d) := by simpa using hEq.symm
        _ = Set.singleton 0 := same_token_subtraction_collapse t₁ I d
    exact distinct_token_subtraction_not_singleton_zero h I hI d hDistinctZero

end MeasurementProvenanceSemantics
