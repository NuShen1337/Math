import Statement.Foundations.Alternation.FoldData
import Statement.Foundations.Alternation.Clock

/-! # The graph of a homomorphism game with no extra commutation tests -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

def game (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj a b := (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (G.Adj a.1 b.1 ∧ ¬ H.Adj a.2 b.2)
  symm := by
    constructor
    rintro _ _ (⟨h,e⟩|⟨h,e⟩)
    · exact .inl ⟨h.symm,e.symm⟩
    · exact .inr ⟨h.symm,fun ha => e ha.symm⟩
  loopless := ⟨by rintro a (⟨_,h⟩|⟨h,_⟩); exact h rfl; exact h.ne rfl⟩

structure QuantumMap [Fintype W] (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W)
    (P : Table (V × W) d) : Prop where
  proj : ∀ x y, IsProjection (P (x,y))
  coeff : ∀ x y i j, F.admits (P (x,y) i j)
  complete : ∀ x, ∑ y, P (x,y) = 1
  orth : ∀ x y z, y ≠ z → P (x,y) * P (x,z) = 0
  edge : ∀ x x', G.Adj x x' → ∀ y y', ¬ H.Adj y y' → P (x,y) * P (x',y') = 0

def labelGraph [Fintype V] (G : SimpleGraph V) : SimpleGraph (Fin (Fintype.card V)) :=
  G.comap (Fintype.equivFin V).symm

def projective [LinearOrder V] [Fintype V] (F : Coeff) (R : Signs V)
    (g : Word V → Bool) (d : ℕ) : ℝ :=
  2 * optimum F (conflict R g).Adj d 0 +
    if g (fun _ => false) = g (fun _ => true) then 0 else 1

end BoundaryDomains.Flips
