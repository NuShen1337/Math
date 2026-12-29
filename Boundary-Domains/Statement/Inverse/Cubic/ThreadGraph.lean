import Statement.Inverse.Cubic.TubeData
import Statement.Inverse.Construction.Definitions

/-! # Replacing each vertex by a path with one position for each neighbor -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

def layers (V : Type) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj a b := a.1 = b.1 ∧ H.Adj a.2 b.2
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.2.ne rfl

def thread (G : SimpleGraph V) (slot : V → Fin (n+1)) : SimpleGraph (V × Site n) where
  Adj a b := (layers V (chain n)).Adj a b ∨
      G.Adj a.1 b.1 ∧ a.2 = evenSite (slot b.1) ∧ b.2 = evenSite (slot a.1)
  symm.symm := by
    rintro x y (h|⟨h,e,f⟩)
    · exact Or.inl h.symm
    exact Or.inr ⟨h.symm,f,e⟩
  loopless.irrefl := by
    rintro x (h|h)
    · exact h.ne rfl
    exact h.1.ne rfl

def span (V : Type) [Fintype V] (r : ℕ) : ℕ := r*Fintype.card V

def place [Fintype V] (r : ℕ) (v : V) : Fin (span V r + 1) :=
  ⟨r*(Fintype.equivFin V v).val,
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Fintype.equivFin V v).isLt.le)⟩

def fan (G : SimpleGraph V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl _, .inr b => b = false
    | .inr a, .inl _ => a = false
    | .inr a, .inr b => a ≠ b
  symm.symm := by
    rintro (a|a) (b|b) h
    · exact h.symm
    · exact h
    · exact h
    · exact Ne.symm h
  loopless.irrefl := by
    rintro (a|a) h
    · exact h.ne rfl
    · exact h rfl

end BoundaryDomains.Cubic
