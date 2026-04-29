import MeasurementProvenanceSemantics.Syntax

set_option autoImplicit false

namespace MeasurementProvenanceSemantics

universe u

abbrev Set (α : Type u) := α → Prop

instance {α : Type u} : Membership α (Set α) where
  mem s x := s x

def Subset {α : Type u} (s t : Set α) : Prop :=
  ∀ ⦃x : α⦄, x ∈ s → x ∈ t

infix:50 " ⊆ " => Subset

namespace Set

variable {α : Type u}

def singleton (a : α) : Set α :=
  fun x => x = a

theorem ext {s t : Set α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  funext (fun x => propext (h x))

end Set

/--
Exact-value carrier for the nucleus scaffold.
This remains `Rat` until the formal core needs analytic facts that justify a
larger dependency surface.
-/
abbrev Value := Rat

/--
Assignment of hidden exact values to observation tokens.
-/
abbrev TokenEnv := Token → Value

def Expr.eval : TokenEnv → Expr → Value
  | _, .exact q _ => q
  | σ, .meas t _ _ => σ t
  | σ, .add a b => a.eval σ + b.eval σ
  | σ, .sub a b => a.eval σ - b.eval σ
  | σ, .mul a b => a.eval σ * b.eval σ
  | σ, .div a b => a.eval σ / b.eval σ
  | σ, .neg a => -a.eval σ

/--
`TokenConsistent σ e` is the side condition that every measured leaf in `e`
receives a value inside its declared interval.
-/
def TokenConsistent (σ : TokenEnv) : Expr → Prop
  | .exact _ _ => True
  | .meas t I _ => I.Contains (σ t)
  | .add a b => TokenConsistent σ a ∧ TokenConsistent σ b
  | .sub a b => TokenConsistent σ a ∧ TokenConsistent σ b
  | .mul a b => TokenConsistent σ a ∧ TokenConsistent σ b
  | .div a b => TokenConsistent σ a ∧ TokenConsistent σ b
  | .neg a => TokenConsistent σ a

/--
Warranted enclosure of `e` under token-consistent realizations.
-/
def Enclosure (e : Expr) : Set Value :=
  fun v => ∃ σ : TokenEnv, TokenConsistent σ e ∧ e.eval σ = v

theorem enclosure_exact (q : Value) (d : Dimension) :
    Enclosure (.exact q d) = Set.singleton q := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases hx with ⟨σ, _hσ, hEval⟩
    simpa [Set.singleton, Expr.eval] using hEval.symm
  · intro hx
    have hxq : x = q := by
      simpa [Set.singleton] using hx
    subst x
    exact ⟨fun _ => 0, trivial, by simp [Expr.eval]⟩

/--
Thin rewrite-facing judgment layer: `e'` is licensed when its enclosure is
contained in `e`'s enclosure.

This captures the one-directional claim-tightening relation used by the
rewrite-classification layer. A separate equivalence notion is used when two
expressions warrant exactly the same enclosure.
-/
def Licensed (e e' : Expr) : Prop :=
  Enclosure e' ⊆ Enclosure e

end MeasurementProvenanceSemantics
