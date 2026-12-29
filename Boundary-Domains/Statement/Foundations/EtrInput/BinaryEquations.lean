import Statement.Foundations.EtrInput.BitRecords
import Statement.Foundations.FiniteDecision.Problems

/-! # Prefix arithmetic expressions with binary names and rational constants -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

inductive Arithmetic where
  | variableName (x : Bits)
  | rational (q : ℚ)
  | addition (x y : Arithmetic)
  | product (x y : Arithmetic)

def Arithmetic.eval (v : Bits → ℝ) : Arithmetic → ℝ
  | .variableName k => v k
  | .rational q => q
  | .addition p q => p.eval v + q.eval v
  | .product p q => p.eval v * q.eval v

def text : Arithmetic → Bits
  | .variableName k => [false,false] ++ fieldCode k
  | .rational q => [false,true] ++ ratCode q
  | .addition p q => [true,false] ++ text p ++ text q
  | .product p q => [true,true] ++ text p ++ text q

def root (p : Arithmetic) : Prop := ∃ v : Bits → ℝ, p.eval v = 0

def equations : Problem := ⟨Arithmetic,text,root⟩

def rewrite : Term → Arithmetic
  | .coord k => .variableName (keyCode k)
  | .const q => .rational q
  | .plus p q => .addition (rewrite p) (rewrite q)
  | .times p q => .product (rewrite p) (rewrite q)

inductive Token where
  | variableName (k : Key)
  | rational (q : ℚ)
  | addition
  | product

def tokens : Term → List Token
  | .coord k => [.variableName k]
  | .const q => [.rational q]
  | .plus p q => .addition :: (tokens p ++ tokens q)
  | .times p q => .product :: (tokens p ++ tokens q)

def oldWord : Token → Bits
  | .variableName k => [false,false] ++ keyCode k
  | .rational q => [false,true] ++ ratCode q
  | .addition => [true,false]
  | .product => [true,true]

def newWord : Token → Bits
  | .variableName k => [false,false] ++ fieldCode (keyCode k)
  | t => oldWord t

def endSymbol (w : Bits) (i : ℕ) :=
  if readTag w i = 0 then (afterUnary w)^[6] (i+2)
  else if readTag w i = 1 then (afterField w)^[3] (i+2)
  else i+2

def tokenImage (w : Bits) (i : ℕ) : Bits :=
  if readTag w i = 0 then
    [false,false] ++ fieldCode (slice w (i+2) (endSymbol w i - (i+2)))
  else slice w i (endSymbol w i - i)

end BoundaryDomains.EtrInput
