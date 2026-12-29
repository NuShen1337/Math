import Statement.Inverse.EffectiveOrder.DecodeInputs
import Statement.Inverse.Paths.ScriptData

/-! # Short sums before the bound on the number of wire steps -/

noncomputable section
namespace BoundaryDomains.Compiler

open Program Short

/-- Use an identity for either missing factor. A sign may be on either factor. -/
structure QuadraticInput (V J : Type) where
  count : J → ℕ
  bound : ∀ j, count j ≤ 5
  pair : ∀ j, Fin (count j) → Duo V

namespace QuadraticInput

variable {V J : Type} (p : QuadraticInput V J) {m : ℕ}

abbrev Occ := Σ j, Fin (p.count j)

def term (X : Table V m) (i : p.Occ) : Square m :=
  (p.pair i.1 i.2).1.read X * (p.pair i.1 i.2).2.read X

def value (X : Table V m) (j : J) := ∑ a, p.term X ⟨j,a⟩

def final (j : J) : Row (V ⊕ p.Occ) :=
  if h : 0 < p.count j then
    ⟨p.count j,h,fun a => [.var (.inr ⟨j,a⟩)],fun _ => Nat.zero_lt_one,by
      simpa using (p.bound j).trans (show 5 ≤ 8 by decide)⟩
  else gateRecord (.root (.one,.neg .one))

def rows : J ⊕ p.Occ → Row (V ⊕ p.Occ)
  | .inl j => p.final j
  | .inr i => gateRecord (.record (.var (.inr i))
      ((p.pair i.1 i.2).1.rename Sum.inl) ((p.pair i.1 i.2).2.rename Sum.inl))

def extend (X : Table V m) : Table (V ⊕ p.Occ) m := joined X (p.term X)

end QuadraticInput
end BoundaryDomains.Compiler
