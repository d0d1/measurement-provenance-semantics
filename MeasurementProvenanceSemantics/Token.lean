set_option autoImplicit false

namespace MeasurementProvenanceSemantics

/--
Opaque observation token for the token-sensitive measurement semantics.
This is scaffold only; no provenance algebra is introduced here.
-/
structure Token where
  id : Nat
deriving DecidableEq, Repr

end MeasurementProvenanceSemantics
