import Statement.Inverse.Shortening.ChainData
import Statement.Inverse.Shortening.BundleData
import Statement.Inverse.Shortening.RunData

/-! # The cost of one compressed equation -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

def signed (a : ℤ) (x : Atom V) : Duo V := if 0 ≤ a then (x,x) else (.neg x,.neg x)

def reassociate : (V ⊕ I) ⊕ W → V ⊕ (I ⊕ W)
  | .inl (.inl v) => .inl v
  | .inl (.inr i) => .inr (.inl i)
  | .inr w => .inr (.inr w)

def earlier : V ⊕ I → V ⊕ (I ⊕ W) := splice Sum.inl

def finish [Fintype I] (P : Network (V ⊕ I)) (R : List (Gate (V ⊕ I))) : Network V where
  Aux := I ⊕ P.Aux
  finite := inferInstance
  rows := (Gate.root P.result :: P.rows).map (Gate.rename reassociate) ++
    R.map (Gate.rename earlier)
  result := liftPair reassociate P.result

def chains (S : I → Term V) (i : I) := chain (S i).2

def original [Fintype I] (S : I → Term V) (X : Table V d) :=
  ∑ i, ((S i).1:ℂ) • wordValue X (S i).2

variable [Fintype I] (S : I → Term V)

def denom := ∏ i, (S i).1.den

def integer (i : I) : ℤ := (↑(denom S / (S i).1.den) : ℤ) * (S i).1.num

def multiplicity (i : I) := (integer S i).natAbs

def leaves (i : I) := signed (integer S i) (privateAtom (chains S) i)

def average [IndexOrder I] := balanced (multiplicity S) (leaves S)

def recorded (Z : Table (V ⊕ Bundle (chains S)) d) :=
  ∑ i, ((S i).1:ℂ) • (privateAtom (chains S) i).read Z

def scale : ℝ := denom S / 2^depth (multiplicity S)

def wordPrice : ℝ := ∑ i, ‖((S i).1:ℂ)‖ * (S i).2.length

def readPrice [IndexOrder I] : ℝ := (scale S)⁻¹ * (1+(average S).count) + wordPrice S

def buildPrice : ℝ := 2 * scale S

def circuit [IndexOrder I] := finish (average S).network (aggregate (chains S))

def terms (f : Expr V) (i : Fin (expand f).length) := (expand f)[i]

def oneEquation (f : Expr V) := circuit (terms f)

def allowance (f : Expr V) := max (readPrice (terms f)) (buildPrice (terms f))

end BoundaryDomains.Short
