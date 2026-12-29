import Statement.Inverse.PauliPairs.PairData
import Statement.Foundations.Reader.ReaderGraph
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! # Six square contexts and sixteen contexts per pair of squares -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

abbrev Pair (r : ℕ) := Σ j : Fin r, Fin j.val

def low (p : Pair r) : Fin r := ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩

abbrev Context (r : ℕ) := (Fin r × Prompt) ⊕ (Pair r × Answer × Answer)

abbrev Label (r : ℕ) := Fin r × (Answer ⊕ Fin 5)

abbrev Node (r : ℕ) := Context r × Answer

def quota (r : ℕ) := 6*r+16*Nat.choose r 2

def base (i : Fin r) (p : Prompt) : Context r := .inl (i,p)

def corner (i : Fin r) (a : Answer) : Label r := (i,.inl a)

def aux (i : Fin r) (k : Fin 5) : Label r := (i,.inr k)

def left : Context r → Label r
  | .inl (i,.r₁) => corner i (false,false)
  | .inl (i,.r₂) => corner i (true,true)
  | .inl (i,.r₃) => aux i 2
  | .inl (i,.c₁) => corner i (false,false)
  | .inl (i,.c₂) => corner i (true,false)
  | .inl (i,.c₃) => aux i 0
  | .inr (p,a,_) => corner (low p) a

def right : Context r → Label r
  | .inl (i,.r₁) => corner i (true,false)
  | .inl (i,.r₂) => corner i (false,true)
  | .inl (i,.r₃) => aux i 3
  | .inl (i,.c₁) => corner i (true,true)
  | .inl (i,.c₂) => corner i (false,true)
  | .inl (i,.c₃) => aux i 1
  | .inr (p,_,b) => corner p.1 b

def third : Context r → Option (Label r × Cell)
  | .inl (i,.r₁) => some (aux i 0,.pair)
  | .inl (i,.r₂) => some (aux i 1,.pair)
  | .inl (i,.r₃) => some (aux i 4,.pair)
  | .inl (i,.c₁) => some (aux i 2,.pair)
  | .inl (i,.c₂) => some (aux i 3,.pair)
  | .inl (i,.c₃) => some (aux i 4,.odd)
  | .inr _ => none

def home : Label r → Context r × Cell
  | (i,.inl (false,false)) => (base i .r₁,.fst)
  | (i,.inl (true,false)) => (base i .r₁,.snd)
  | (i,.inl (true,true)) => (base i .r₂,.fst)
  | (i,.inl (false,true)) => (base i .r₂,.snd)
  | (i,.inr 0) => (base i .r₁,.pair)
  | (i,.inr 1) => (base i .r₂,.pair)
  | (i,.inr 2) => (base i .r₃,.fst)
  | (i,.inr 3) => (base i .r₃,.snd)
  | (i,.inr _) => (base i .r₃,.pair)

def Occurs (q : Context r) (c : Cell) (v : Label r) : Prop :=
  (left q = v ∧ c = .fst) ∨ (right q = v ∧ c = .snd) ∨ third q = some (v,c)

def Opposed (x y : Node r) : Prop :=
  ∃ v c e s t u, Occurs x.1 c v ∧ Occurs y.1 e v ∧
    x.2 = position c s t ∧ y.2 = position e (!s) u

def graph (r : ℕ) : SimpleGraph (Node r) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ Opposed x y)
  symm := by
    constructor
    rintro x y ⟨hne,h|⟨v,c,e,s,t,u,hx,hy,h,k⟩⟩
    · exact ⟨hne.symm,.inl h.symm⟩
    · exact ⟨hne.symm,.inr ⟨v,e,c,!s,u,t,hy,hx,k,by simpa using h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end BoundaryDomains.Coupled
