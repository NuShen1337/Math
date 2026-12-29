import Statement.Foundations.Experiments.JoinData

/-! # Disjoint copies and the independent branch of a clipped graph -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

def repeatGraph (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def isolated (m : ℕ) : SimpleGraph (Fin m) := ⊥

def clipped (H : SimpleGraph W) (G : SimpleGraph V) (k m : ℕ) :=
  graphJoin (H ⊕g repeatGraph G k) (isolated m)

def gap [Fintype V] (G : SimpleGraph V) := soft .complex G.Adj - strict .complex G.Adj

def unitValues [Fintype V] (G : SimpleGraph V) (B : ℕ) : Prop :=
  1 ≤ B ∧ Nonempty V ∧ strict .complex G.Adj = (B:ℝ) - 1 ∧ soft .complex G.Adj = (B:ℝ)

def plateau [Fintype V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (F : Coeff) (d : ℕ), 0 < d → optimum F G.Adj d 0 = (m:ℝ)

end BoundaryDomains.Clip
