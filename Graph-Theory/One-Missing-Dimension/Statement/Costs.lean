import Statement.Lists

/-! The price of a signed list in a fixed dimension. -/

noncomputable section
namespace Fifteen
open Module
open PackingToRank (Space)

variable {D E : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Module.End ℂ E

def rk (T : Op E) : ℕ := finrank ℂ (LinearMap.range T)

abbrev Iso (D : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D] := D ≃ₗᵢ[ℂ] D

abbrev ident (D : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D] : Iso D :=
  LinearIsometryEquiv.refl ℂ D

def pm (b : Bool) : ℂ := if b then -1 else 1

variable {X : Type}

def direction (U : X → Iso D) (a : X × Bool) : Iso D :=
  if a.2 then (U a.1).symm else U a.1

namespace Formula
variable (f : Formula X) (U : X → Iso D)

def move (k : Fin f.n) : Iso D :=
  match f.act k with
  | none => ident D
  | some a => direction U a

/-- Each step applies its letter to the value stored at the preceding
position or to the common input. -/
def walk (k : Fin f.n) : Op D :=
  (f.move U k).toLinearEquiv.toLinearMap *
    match _h : f.prev k with
    | none => 1
    | some l => walk l
termination_by k.val
decreasing_by exact f.before k l _h

def residual : Op D := ∑ k ∈ f.terms, pm (f.neg k) • f.walk U k

end Formula

variable {I : Type} [Fintype I] (P : I → Formula X)

def cost (U : X → Iso D) := ∑ i, (P i).weight * rk ((P i).residual U)

def costs (d : ℕ) : Set ℕ := Set.range (cost P (D := Space d))

abbrev V₀ := Vertex seven B ⊕ (Fin (Q twist B) × Axis)
abbrev V₁ := Vertex seven B ⊕ Vertex twist B

end Fifteen
end
