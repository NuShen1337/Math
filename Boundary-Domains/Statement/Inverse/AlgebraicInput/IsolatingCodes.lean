import Statement.Inverse.Shared.SharedData
import Statement.Inverse.EffectiveProgram.NumberedProgram
import Mathlib.Computability.Partrec

/-! # A decidable search over scalar tests and polynomial divisors -/

namespace BoundaryDomains.Isolator

abbrev Coefs := Σ n : ℕ, Fin n → ℚ

def atRat (f : Coefs) (x : ℚ) : ℚ := ∑ i : Fin f.1, f.2 i * x^i.val

def scale (f : Coefs) : ℚ := 1 + ∑ i : Fin f.1, |f.2 i| * 4^i.val

structure Data where
  p : Coefs
  lo : ℚ
  hi : ℚ

def linear (x : ℚ) : Data :=
  ⟨⟨2,fun i => if i.val = 0 then -x else 1⟩,x-1,x+1⟩

def bracket (A : Data) : Data :=
  if atRat A.p A.lo = 0 then linear A.lo
  else if atRat A.p A.hi = 0 then linear A.hi
  else A

def zeroTest (A : Data) : Bool :=
  decide (A.lo < 0 ∧ 0 < A.hi ∧ atRat A.p 0 = 0)

structure Test where
  m : ℕ
  k : ℕ
  l : ℚ
  h : ℚ
  q : Coefs
  r : Coefs

abbrev Payload := ℕ × ℕ × ℚ × ℚ × Coefs × Coefs

def candidate (n : ℕ) : Test :=
  match (Encodable.decode n : Option Payload) with
  | some (m,k,l,h,q,r) => ⟨m,k,l,h,q,r⟩
  | none => ⟨0,0,0,0,⟨0,fun _ => 0⟩,⟨0,fun _ => 0⟩⟩

def samples (A : Data) (c : Test) := A.p.1 + c.q.1 + c.r.1 + 1

def accepts (A : Data) (c : Test) : Bool :=
  decide (0 < c.m ∧ 0 < c.l ∧ c.l < c.h ∧ c.h < 3 ∧
    c.m*A.lo-c.k < c.l ∧ c.h < c.m*A.hi-c.k ∧
    atRat c.q c.l < 0 ∧ 0 < atRat c.q c.h ∧
    (2 ≤ c.l ∨ (c.l ≤ 2 ∧ 2 ≤ c.h ∧ atRat c.q 2 = 0)) ∧
    ∀ i : Fin (samples A c), atRat c.q i.val * atRat c.r i.val =
      atRat A.p (((i.val:ℚ)+c.k)/c.m))

def Terminates (A : Data) : Prop :=
  zeroTest A = true ∨ ∃ n, accepts A (candidate n) = true

def search (A : Data) (h : Terminates A) : Option Test :=
  if hz : zeroTest A = true then none
  else some (candidate (Nat.find (h.resolve_left hz)))

end BoundaryDomains.Isolator
