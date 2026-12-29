import Statement.Inverse.GraphScore.ClosureData
import Theoretical.Inverse.GraphScore.NoLoops

/-! # Replacing the oriented tests by a simple graph preserves all finite feasible sets -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem undirected_fits (E : V → V → Prop) (h : ∀ v, ¬ E v v) (P : Table V d) :
    Fits F (undirected E h).Adj z P ↔ Fits F E z P := by
  constructor
  · intro hp
    exact ⟨hp.proj,hp.coeff,fun i j he => hp.edge _ _ (Or.inl he)⟩
  · intro hp
    refine ⟨hp.proj,hp.coeff,?_⟩
    rintro i j (he|he)
    · exact hp.edge i j he
    · rw [← l2_opNorm_conjTranspose,conjTranspose_mul,
        (hp.proj i).hermitian,(hp.proj j).hermitian]
      exact hp.edge j i he

theorem undirected_optimum [Fintype V] (F : Coeff) (E : V → V → Prop)
    (h : ∀ v, ¬E v v) (d : ℕ) (z : ℝ) :
    optimum F (undirected E h).Adj d z = optimum F E d z := by
  simp only [optimum,scores,undirected_fits]

theorem light_simple [Fintype J] (L : J → Row V) :
    ∃ H : SimpleGraph (Light L), ∀ (F : Coeff) (d : ℕ) (z : ℝ),
      optimum F H.Adj d z = optimum F (lightGraph L) d z := by
  exact ⟨_,fun F d z => undirected_optimum F (lightGraph L) (light_no_loop L) d z⟩

theorem sharp_simple [Fintype J] (L : J → Row V) (B : ℕ) :
    ∃ H : SimpleGraph (Sharp L B), ∀ (F : Coeff) (d : ℕ) (z : ℝ),
      optimum F H.Adj d z = optimum F (sharpGraph L B) d z := by
  exact ⟨_,fun F d z => undirected_optimum F (sharpGraph L B) (sharp_no_loop L B) d z⟩

end BoundaryDomains.Compiler
