import Theoretical.Foundations.TwoPlayers.TensorProbabilities

/-! # From acceptance on the unit sphere to loss on arbitrary nonzero vectors -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset Saturation Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n : ℕ} {G : Arena m n} {M N : Strategy m n d} {P Q : Square d}

theorem perfect_vector (hm : Measurement M) (hn : Measurement N) {T : Square d}
    (ht : energy T = 1) (hs : tensorSuccess G M N T = 1) :
    T ≠ 0 ∧ G.vectorLoss M N T = 0 := by
  have hl := tensor_budget G hm hn T
  rw [hs,ht,add_eq_left] at hl
  refine ⟨fun hz => ?_, by rw [Arena.vectorLoss,hl,zero_div]⟩
  exact one_ne_zero (ht.symm.trans ((energy_zero T).mpr hz))

theorem sound_vector (hm : Measurement M) (hn : Measurement N)
    (hs : ∀ R : Square d, energy R = 1 → tensorSuccess G M N R ≤ 1/2)
    {T : Square d} (ht : T ≠ 0) : 1/2 ≤ G.vectorLoss M N T := by
  have hp : 0 < energy T := (energy_nonneg T).lt_of_ne
    (fun h => ht ((energy_zero T).mp h.symm))
  let r := (Real.sqrt (energy T))⁻¹
  have hr : r^2 = (energy T)⁻¹ := by dsimp [r]; rw [inv_pow,Real.sq_sqrt hp.le]
  have hu : energy (r • T) = 1 := by rw [energy_scale_real,hr,inv_mul_cancel₀ hp.ne']
  have hb := hs _ hu
  rw [tensor_scale,hr,← div_eq_inv_mul,div_le_iff₀ hp] at hb
  rw [Arena.vectorLoss,le_div_iff₀ hp]
  linarith [tensor_budget G hm hn T]

end BoundaryDomains.Effective
