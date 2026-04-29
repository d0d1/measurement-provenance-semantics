import MeasurementProvenanceSemantics.Token

set_option autoImplicit false

namespace MeasurementProvenanceSemantics

/--
Tiny placeholder for dimensions.
The current formalization needs dimensions to be carried by syntax, but not a broad units framework.
-/
inductive Dimension where
  | scalar
deriving DecidableEq, Repr

/--
Bounded enclosure carrier for the initial nucleus scaffold.
This uses rationals for now to avoid pulling analysis libraries into the first skeleton.
-/
structure Interval where
  lo : Rat
  hi : Rat
  h_le : lo ≤ hi
deriving Repr

def Interval.Contains (I : Interval) (q : Rat) : Prop :=
  I.lo ≤ q ∧ q ≤ I.hi

theorem Interval.left_mem (I : Interval) : I.Contains I.lo := by
  dsimp [Interval.Contains]
  exact ⟨by simp, I.h_le⟩

theorem Interval.right_mem (I : Interval) : I.Contains I.hi := by
  dsimp [Interval.Contains]
  exact ⟨I.h_le, by simp⟩

theorem Interval.endpoints_sub_ne_zero (I : Interval) (h : I.lo < I.hi) :
    I.hi - I.lo ≠ 0 := by
  intro hSub
  have hPos : (0 : Rat) < I.hi - I.lo := (Rat.lt_iff_sub_pos I.lo I.hi).mp h
  have hNot : ¬ ((0 : Rat) < 0) := Rat.lt_irrefl
  exact hNot (hSub ▸ hPos)

/--
Small expression language for the token-sensitive semantic core.
This file only fixes syntax and status-carrying leaves.
-/
inductive Expr where
  | exact : Rat → Dimension → Expr
  | meas : Token → Interval → Dimension → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  | neg : Expr → Expr
deriving Repr

def Expr.isExact : Expr → Bool
  | .exact _ _ => true
  | .meas _ _ _ => false
  | .add a b => a.isExact && b.isExact
  | .sub a b => a.isExact && b.isExact
  | .mul a b => a.isExact && b.isExact
  | .div a b => a.isExact && b.isExact
  | .neg a => a.isExact

end MeasurementProvenanceSemantics
