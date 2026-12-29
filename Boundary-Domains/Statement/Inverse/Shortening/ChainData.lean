import Statement.Inverse.Shortening.MeanData

/-! # One private product chain per occurrence of a word -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

abbrev Letter (V : Type) := V × Bool

abbrev Wrd (V : Type) := List (Letter V)

def letter (i : Letter V) : Atom V := if i.2 then .rev i.1 else .var i.1

def wordValue (X : Table V d) : Wrd V → Square d
  | [] => 1
  | a :: w => (letter a).read X * wordValue X w

def turn (w : Wrd V) : Wrd V :=
  w.reverse.map fun i => (i.1,!i.2)

def Network.output (P : Network V) (X : Table V d) (Y : Table P.Aux d) :=
  P.result.1.read (joined X Y)

def tailWire : V ⊕ W → V ⊕ (Unit ⊕ W) := splice Sum.inr

def Network.prepend (P : Network V) (a : Letter V) : Network V where
  Aux := Unit ⊕ P.Aux
  finite := inferInstance
  rows := Gate.record (.var (.inr (.inl ()))) ((letter a).rename Sum.inl)
    (P.result.1.rename tailWire) :: P.rows.map (Gate.rename tailWire)
  result := (.var (.inr (.inl ())),.var (.inr (.inl ())))

def chain : Wrd V → Network V
  | [] => Network.pure (.one,.one)
  | a :: w => (chain w).prepend a

def place (A : Square d) (Y : Table W d) := joined (fun _ : Unit => A) Y

abbrev Term (V : Type) := ℚ × Wrd V

def polynomial (X : Table V d) (L : List (Term V)) :=
  (L.map fun p => (p.1:ℂ) • wordValue X p.2).sum

def times (L M : List (Term V)) : List (Term V) :=
  L.flatMap fun p => M.map fun q => (p.1*q.1,p.2++q.2)

def expand : Expr V → List (Term V)
  | .var i => [(1,[(i,false)])]
  | .const q => [(q,[])]
  | .add f g => expand f ++ expand g
  | .mul f g => times (expand f) (expand g)
  | .adj f => (expand f).map fun p => (p.1,turn p.2)

end BoundaryDomains.Short
