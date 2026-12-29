import Statement.Foundations.FullWindow.AllowedRows
import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.FullWindow.RetainedRows

/-! # Extending a table by zero at every removed answer -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

variable {U : Table G.vertices d}

theorem Arena.vertex_iff (G : Arena m n) (u : Fin m × Fin n) :
    u ∈ G.vertices ↔ u.2 ∈ G.allowed u.1 := by
  simp only [Arena.vertices,mem_filter,mem_univ,true_and]

theorem Arena.allowed_iff (G : Arena m n) (x : Fin m) (a : Fin n) :
    a ∈ G.allowed x ↔ ¬G.rejects x x a a := by
  simp only [Arena.allowed,mem_filter,mem_univ,true_and]

theorem Arena.removed_zero (U : Table G.vertices d) (x : Fin m) (a : Fin n)
    (ha : a ∉ G.allowed x) : Saturation.answers (anchored (G.padZeros U)) x a = 0 := by
  have hu : (x,a) ∉ G.vertices := fun h => ha ((G.vertex_iff (x,a)).mp h)
  simp only [Saturation.answers,anchored,Arena.padZeros,hu,↓reduceDIte]

theorem Arena.forbidden_zero (U : Table G.vertices d) (u : Fin m × Fin n)
    (h : G.graph.Adj (some u) none) : G.padZeros U u = 0 := by
  have hu : G.rejects u.1 u.1 u.2 u.2 := h.2.resolve_left (fun hf => hf)
  exact Arena.removed_zero U u.1 u.2 (fun ha => (G.allowed_iff _ _).mp ha hu)

theorem Arena.pad_fits (h : Fits F G.trimmed.Adj z U) (hz : 0 ≤ z) :
    Fits F G.graph.Adj z (anchored (G.padZeros U)) := by
  constructor
  · rintro (_|u)
    · exact projection_one _
    · simp only [anchored,Arena.padZeros]
      split
      · exact h.proj _
      · exact projection_zero _
  · rintro (_|u) i j
    · exact Alignment.identity_field F i j
    · simp only [anchored,Arena.padZeros]
      split
      · exact h.coeff _ _ _
      · exact F.zero
  · rintro (_|u) (_|v) he
    · exact (he.1 rfl).elim
    · rw [anchored,anchored,Arena.forbidden_zero U v he.symm,Matrix.mul_zero,norm_zero]
      exact hz
    · rw [anchored,anchored,Arena.forbidden_zero U u he,Matrix.zero_mul,norm_zero]
      exact hz
    · simp only [anchored,Arena.padZeros]
      split
      · rename_i hu
        split
        · rename_i hv
          exact h.edge ⟨u,hu⟩ ⟨v,hv⟩ he
        · rw [Matrix.mul_zero,norm_zero]
          exact hz
      · rw [Matrix.zero_mul,norm_zero]
        exact hz

end BoundaryDomains.Saturation
