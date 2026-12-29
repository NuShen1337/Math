import Statement.Inverse.Shortening.GateData

/-! # Syntax of the binary average tree -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

def splice (f : W → I) : V ⊕ W → V ⊕ I := Sum.map id f

def leftWire : V ⊕ W → V ⊕ (Bool ⊕ W ⊕ I) := splice (fun v => .inr (.inl v))

def rightWire : V ⊕ I → V ⊕ (Bool ⊕ W ⊕ I) := splice (fun v => .inr (.inr v))

def newPair : Duo (V ⊕ (Bool ⊕ W ⊕ I)) :=
  (.var (.inr (.inl false)),.var (.inr (.inl true)))

def Network.pure (p : Duo V) : Network V where
  Aux := Empty
  finite := inferInstance
  rows := []
  result := liftPair Sum.inl p

def Network.combine (P Q : Network V) : Network V where
  Aux := Bool ⊕ P.Aux ⊕ Q.Aux
  finite := inferInstance
  rows :=
    Gate.mean newPair (liftPair leftWire P.result) (liftPair rightWire Q.result) ::
      (P.rows.map (Gate.rename leftWire) ++ Q.rows.map (Gate.rename rightWire))
  result := newPair

def Tree.network : Tree V → Network V
  | .leaf p => Network.pure p
  | .node l r => l.network.combine r.network

def Network.charge (P : Network V) (X : Table V d) (Y : Table P.Aux d) (t : ℝ) :=
  defects P.rows t (joined X Y)

def Network.read (P : Network V) (X : Table V d) (Y : Table P.Aux d) :=
  midpoint P.result (joined X Y)

def half (M N : Square d) := (2:ℂ)⁻¹ • (M+N)

def localError (Z M N : Square d) := (4:ℂ) • (Z - half M N)

def extend (A : Table Bool d) (Y : Table W d) (Z : Table I d) := joined A (joined Y Z)


end BoundaryDomains.Short
