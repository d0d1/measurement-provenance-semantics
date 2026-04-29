import MeasurementProvenanceSemantics.Semantics

set_option autoImplicit false

namespace MeasurementProvenanceSemantics

/--
Provenance-blind expression carrier for the backup comparator layer.
It preserves dimensions and interval declarations but erases token identity.
-/
inductive BlindExpr where
  | exact : Rat → Dimension → BlindExpr
  | meas : Interval → Dimension → BlindExpr
  | add : BlindExpr → BlindExpr → BlindExpr
  | sub : BlindExpr → BlindExpr → BlindExpr
  | mul : BlindExpr → BlindExpr → BlindExpr
  | div : BlindExpr → BlindExpr → BlindExpr
  | neg : BlindExpr → BlindExpr
deriving Repr

/--
Forgetful map from the token-sensitive syntax into the provenance-blind comparator layer.
Repeated occurrences of the same token therefore become just repeated uses of the same interval leaf.
-/
def forgetTokens : Expr → BlindExpr
  | .exact q d => .exact q d
  | .meas _ I d => .meas I d
  | .add a b => .add (forgetTokens a) (forgetTokens b)
  | .sub a b => .sub (forgetTokens a) (forgetTokens b)
  | .mul a b => .mul (forgetTokens a) (forgetTokens b)
  | .div a b => .div (forgetTokens a) (forgetTokens b)
  | .neg a => .neg (forgetTokens a)

/--
Provenance-blind enclosure semantics.
Each constructor combines interval/equality information compositionally, without any shared-token
assignment layer; repeated measurement occurrences are therefore treated only through their interval
summaries.
-/
def BlindEnclosure : BlindExpr → Set Value
  | .exact q _ => Set.singleton q
  | .meas I _ => fun v => I.Contains v
  | .add a b =>
      fun v =>
        ∃ va vb,
          va ∈ BlindEnclosure a ∧
          vb ∈ BlindEnclosure b ∧
          va + vb = v
  | .sub a b =>
      fun v =>
        ∃ va vb,
          va ∈ BlindEnclosure a ∧
          vb ∈ BlindEnclosure b ∧
          va - vb = v
  | .mul a b =>
      fun v =>
        ∃ va vb,
          va ∈ BlindEnclosure a ∧
          vb ∈ BlindEnclosure b ∧
          va * vb = v
  | .div a b =>
      fun v =>
        ∃ va vb,
          va ∈ BlindEnclosure a ∧
          vb ∈ BlindEnclosure b ∧
          va / vb = v
  | .neg a =>
      fun v =>
        ∃ va,
          va ∈ BlindEnclosure a ∧
          -va = v

end MeasurementProvenanceSemantics
