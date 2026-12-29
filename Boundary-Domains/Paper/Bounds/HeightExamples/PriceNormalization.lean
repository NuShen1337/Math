import Theoretical.Bounds.HeightExamples.RawHeight

/-! # The spectral prices use the entry degree times absolute logarithmic heights -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

theorem absolute_prices (g : AlgebraicGram) :
    (∃ z : entryField g, (z:ℂ) = (pseudoDet (data g) : ℂ) ∧
      firstPrice g = (finrank ℚ (entryField g):ℝ) * NumberField.absLogHeight₁ z) ∧
    secondPrice g = (finrank ℚ (entryField g):ℝ) *
      ∑ i ∈ univ.filter (fun i => 0 < (data g).value i), NumberField.absLogHeight₁ (eigen g i) := by
  constructor
  · obtain ⟨z,hz⟩ := descent g
    refine ⟨z,hz,?_⟩
    have he : {x : ℝ | ∃ w : entryField g, (w:ℂ) = (pseudoDet (data g) : ℂ) ∧ logHeight₁ w = x} =
        {logHeight₁ z} := by
      ext x
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact congrArg logHeight₁ (Subtype.ext (hw.trans hz.symm))
      · rintro (rfl : x = _)
        exact ⟨z,hz,rfl⟩
    have hk : (finrank ℚ (entryField g):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [firstPrice,he,csSup_singleton,absolute_degree,mul_div_cancel₀ _ hk]
  rw [secondPrice,sum_filter]
  refine congrArg ((finrank ℚ (entryField g):ℝ) * ·) (sum_congr rfl fun i _ => ?_)
  split
  · exact (absolute_degree _).symm
  · next h =>
    have h0 : (data g).value i = 0 := le_antisymm (not_lt.mp h) (g.pos.eigenvalues_nonneg i)
    have h1 : eigen g i = 0 := Subtype.ext (by change ((data g).value i : ℂ) = 0; simp [h0])
    simp [h1]

end BoundaryDomains.Bounds.LogPotential
