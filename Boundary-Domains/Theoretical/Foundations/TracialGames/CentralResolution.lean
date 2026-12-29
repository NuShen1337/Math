import Theoretical.Foundations.TracialGames.TraceDensity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! # Spectral projections of a central self-adjoint element -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

open Saturation

variable {m n d k : ℕ} {A : StarSubalgebra ℂ (Square d)} {G : Arena m n}

theorem finite_spectral_resolution {D : Square d} (hd : IsSelfAdjoint D) (hA : D ∈ A)
    (hc : ∀ X : A, Commute D X.val) :
    ∃ (s : Finset ℝ) (P : ℝ → Square d),
      D = ∑ r ∈ s, r • P r ∧ ∀ r, P r ∈ A ∧ IsProjection (P r) ∧
      (∀ X : A, Commute (P r) X.val) ∧ D*P r = r • P r := by
  have hs : (_root_.spectrum ℝ D).Finite := Matrix.finite_real_spectrum
  have _ : IsClosed (A : Set (Square d)) :=
    A.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  let s := hs.toFinset
  let f (r x : ℝ) : ℝ := if x = r then 1 else 0
  let P (r : ℝ) := cfc (f r) D
  have hf (r : ℝ) := hs.continuousOn (f r)
  refine ⟨s,P,?_,fun r => ⟨?_,⟨?_,?_⟩,?_,?_⟩⟩
  · have he : cfc (∑ r ∈ s, fun x => r • f r x) D = cfc (id : ℝ → ℝ) D := by
      apply cfc_congr
      intro x hx
      have h : x ∈ s := hs.mem_toFinset.mpr hx
      simp [Finset.sum_apply,f,h]
    rw [cfc_sum (hf := fun i _ => hs.continuousOn _),cfc_id ℝ D hd] at he
    rw [← he]
    exact sum_congr rfl fun i _ => cfc_smul i (f i) D (hf i)
  · exact cfc_mem (𝕜' := ℂ) (f r) hA
  · exact IsSelfAdjoint.cfc (a := D) (f := f r)
  · unfold P
    rw [← cfc_mul _ _ _ (hf r) (hf r)]
    apply cfc_congr
    intro x _
    by_cases h : x = r <;> simp [f,h]
  · intro X
    exact (hc X).cfc_real (f r)
  · have he : cfc (fun x => id x * f r x) D = cfc (fun x => r • f r x) D := by
      apply cfc_congr
      intro x _
      by_cases h : x = r <;> simp [f,h]
    rw [cfc_mul id (f r) D continuousOn_id (hf r),cfc_id ℝ D hd,
      cfc_smul r (f r) D (hf r)] at he
    exact he

end BoundaryDomains.Effective
