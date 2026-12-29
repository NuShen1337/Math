import Statement.Inverse.GraphScore.SharpData

/-! # Writing the finite contact lists with the input equality test -/

namespace BoundaryDomains.Compiler.SharpCode

variable {V J : Type} (L : J → Row V) [DecidableEq (Core L × Bool)]

def crossing (i j : Axis) (s : Bool) : Finset (Core L × Bool) :=
  (between i j).image fun v => (.inl v,s)

def copies (x : Copies L) : Finset (Core L × Bool) :=
  let p := L x.1
  let c := p.copy x.2
  {(.inr (.inl (p.var x.2)),true),(.inr (.inr x),true)} ∪
    crossing L 1 c.src true ∪ crossing L 2 c.dst true

def steps (j : J) (x : Step (L j)) : Finset (Core L × Bool) :=
  if h : (source ((L j).letter x)).isSome then
    {(.inr (.inr ⟨j,⟨x,h⟩⟩),true)}
  else crossing L ((L j).before x) ((L j).axis x) true

def ends (j : J) (a : Fin (L j).terms) : Finset (Core L × Bool) :=
  let p := L j
  crossing L (p.out p.start) (p.out a) (!(p.minus a ^^ p.minus p.start))

def ports : Trial L → Finset (Core L × Bool)
  | .inl u => u.refs.image fun v => (.inl v,true)
  | .inr (.inl x) => copies L x
  | .inr (.inr (j,false)) => Finset.univ.biUnion (steps L j)
  | .inr (.inr (j,true)) => Finset.univ.biUnion (ends L j)

def tests : Tests (Core L) (Trial L) :=
  ⟨readerPair L,trialSupport L,ports L⟩

def name (B : ℕ) : Sharp L B → NamedSharp L
  | .inl (_,x,s) =>
    .inl ((tests L).layout.label (markAt L x.1 x.2) s)
  | .inr (j,_) => .inr j

end BoundaryDomains.Compiler.SharpCode
