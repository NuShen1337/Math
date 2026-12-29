import Statement.Inverse.TestGraphs.TransportData

/-! # The precise list of reference, variable and step edges -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

def cross (i j : Axis) (s : Bool) : Finset (Core L × Bool) :=
  (between i j).image fun v => (.inl v,s)

def copyPorts (x : Copies L) : Finset (Core L × Bool) :=
  let p := L x.1
  let c := p.copy x.2
  {(.inr (.inl (p.var x.2)),true),(.inr (.inr x),true)} ∪
    cross L 1 c.src true ∪ cross L 2 c.dst true

def stepPorts (j : J) (x : Step (L j)) : Finset (Core L × Bool) :=
  if h : (source ((L j).letter x)).isSome then
    {(.inr (.inr ⟨j,⟨x,h⟩⟩),true)}
  else cross L ((L j).before x) ((L j).axis x) true

def endPorts (j : J) (a : Fin (L j).terms) : Finset (Core L × Bool) :=
  let p := L j
  cross L (p.out p.start) (p.out a) (!(p.minus a ^^ p.minus p.start))

def contactsAt : Trial L → Finset (Core L × Bool)
  | .inl u => u.refs.image fun v => (.inl v,true)
  | .inr (.inl x) => copyPorts L x
  | .inr (.inr (j,false)) => Finset.univ.biUnion (stepPorts L j)
  | .inr (.inr (j,true)) => Finset.univ.biUnion (endPorts L j)

def setup : Tests (Core L) (Trial L) := ⟨readerPair L,trialSupport L,contactsAt L⟩

abbrev Node := Control (Core L) (Trial L)

abbrev Label := ControlMark (Core L) (Trial L)

def Wnode (j : J) : Node L := testSite (Wsite L j)

def Tnode (j : J) : Node L := testSite (Tsite L j)

end BoundaryDomains.Compiler
