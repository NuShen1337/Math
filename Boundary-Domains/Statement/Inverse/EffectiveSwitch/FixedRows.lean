import Statement.Inverse.EffectiveSwitch.FixedAlphabet

/-! # Writing the multiplication and word tests without an undecided label equality -/

namespace BoundaryDomains.CodeGraph

open RootTable Program Short

def sharedKey (i : Fin 3) (g : K) : {l : Fin 3 × K // key i g = l} :=
  letI := tableEq
  if h : g = right Order (Multiplicative.ofAdd g.y) then
    ⟨(i-1,left Order (Multiplicative.ofAdd g.y)),by unfold key; exact ite_eq_left h⟩
  else ⟨(i,g),by unfold key; exact ite_eq_right h⟩

def literal (i : Fin 3) (g : K) : Atom UnitLetter :=
  letI := tableEq
  if h : g = 1 then .one
  else .var (.inl ⟨(sharedKey i g).val,i,g,h,(sharedKey i g).property⟩)

def symbol (s : Symbol Order) : Atom UnitLetter :=
  let i : Fin 3 := if s.1.1 = 0 then 1 else if s.1.1 = 1 then 0 else 2
  let x := literal i (left Order s.1.2)
  if s.2 then RootTable.conjugate x else x

def suffixLetter (i : Fin 2) (k : ℕ) : Atom UnitLetter :=
  if k = 0 then RootTable.power 2 718 0
  else if h : k - 1 < 718 then .var (.inr (.inr (i,⟨k-1,h⟩)))
  else symbol (atLetter (mainWord Order) k)

def fixedRows : UnitIndex → Expr UnitLetter
  | .inl (_,i,g,h) => (Gate.record (literal i (g*h)) (literal i g) (literal i h)).term
  | .inr (.inl (i,k)) =>
    (Gate.record (suffixLetter i k.val) (symbol (atLetter (mainWord Order) k.val))
      (suffixLetter i (k.val+1))).term
  | .inr (.inr (.inl k)) => (powerTest 2 718 k).term
  | .inr (.inr (.inr ())) => fiveTerms 2 718

end BoundaryDomains.CodeGraph
