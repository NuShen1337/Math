import Theoretical.Bounds.KernelCut.MatrixCut

/-! # Exact kernel packing over all four fields -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem kernel_strict [Fintype V] {Z : Cells V b k s} (G : V → V → Prop)
    (hb : 0 < b) (hs : 0 < s) (hz : ∀ v i, Entries F (Z v i)) :
    (k : ℝ)/b * (((s - (defect G Z).rank : ℕ) : ℝ) / s) ≤ strict F G := by
  obtain ⟨L,hL,hf,h,hr⟩ := kernel_projector (field_defect (G := G) hz)
  obtain ⟨R,hR,hc⟩ := strict_rows hz hL hf h
  rw [← hr]
  exact (score_from_count hb hs hc).trans (hR.le_envelope hs)

end BoundaryDomains.Bounds.Capacity
