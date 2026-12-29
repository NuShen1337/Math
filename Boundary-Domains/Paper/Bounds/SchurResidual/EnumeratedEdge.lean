import Theoretical.Bounds.SchurResidual.UniformBudget
import Paper.Bounds.SchurResidual.GridCorrect
import Paper.Bounds.SchurResidual.RealSchur
import Paper.Bounds.SchurResidual.SchurComplexity

/-! # A uniform bound over every digit array including the rejected candidates -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {W : Type} {d b p q D B : ℕ}

theorem grid_edge (c : TriangleGrid.Digits W d b) (x y : W) (hb : b ≤ B)
    (hd : d ≤ D) (hpos : 0 < b) (hq : 0 < q) :
    let U := TriangleGrid.matrices c x
    let V := TriangleGrid.matrices c y
    let A := rational (symmetricTest b p q (digits c x) (digits c y))
    let L := residualBits D (scaleBits B p q)
    edgeCheck b p q U V = check A ∧
    (check A = true ↔ ‖unpack b U * unpack b V‖ ≤ (p:ℝ)/q) ∧
    (check A = false → ∃ z : Fin d → ℚ, z ⬝ᵥ A *ᵥ z < 0) ∧
    ∀ xs : List (Fin d), inputBits (sweep (A,0) xs) ≤ stateBits D L ∧
      ∀ k i j, ∀ t ∈ work (sweep (A,0) xs) k i j,
        Fits t (workBits D L) ∧ width t.value ≤ workBits D L := by
  have hw := edge_certificate (p:=p) hpos hq (digits_boxed c x) (digits_boxed c y)
  have ha := edge_real (digits c x) (digits c y) b p q
  rw [digits_embed,digits_embed] at ha
  have hr := (certified_check (real_symmetric (digits c x) (digits c y) b p q)).2.1
  refine ⟨ha,(ha ▸ hw.1),hr,?_⟩
  have hw' := hw.2.2
  rw [← digits_embed,← digits_embed c y,← real_formula,present_embed] at hw'
  intro xs
  obtain ⟨hs,ht⟩ := hw' xs
  refine ⟨hs.trans (caps_state hd hb),fun k i j t h => ?_⟩
  obtain ⟨hf,hm⟩ := ht k i j t h
  exact ⟨fits_mono hf (caps_work hd hb),hm.trans (caps_work hd hb)⟩

end BoundaryDomains.Bounds.Schur
