import Theoretical.Inverse.RationalAnswers.PerturbColumns

/-! # The rational correction tends to the original projection -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open Filter Topology

theorem eventually_unit {f : ℕ → Square d} (h : Tendsto f atTop (𝓝 1)) :
    ∀ᶠ j in atTop, IsUnit (f j).det := by
  have hv := (continuous_id.matrix_det.tendsto _).comp h
  exact (hv.eventually_ne (by simp)).mono fun _ hj => isUnit_iff_ne_zero.mpr hj

theorem avoid_limit {u v : ℕ → Square d} (hp : IsProjection P) (he : Q*P=0)
    (hu : Tendsto u atTop (𝓝 P)) (hv : Tendsto v atTop (𝓝 Q)) :
    Tendsto (fun j => avoid (u j) (v j)) atTop (𝓝 P) ∧
    ∀ᶠ j in atTop, IsUnit (safeGram (u j) (v j)).det := by
  have hd : Tendsto (fun j => (1-v j)*u j) atTop (𝓝 P) := by
    have hl := (tendsto_const_nhds (x:=(1:Square d)) |>.sub hv).mul hu
    rwa [Matrix.sub_mul,Matrix.one_mul,he,sub_zero] at hl
  have hm : Tendsto (fun j => safeGram (u j) (v j)) atTop (𝓝 1) := by
    have hl := tendsto_const_nhds (x:=(1:Square d)) |>.sub ((hu.mul hv).mul hu)
    rw [Matrix.mul_assoc P Q,he,Matrix.mul_zero,sub_zero] at hl
    exact hl
  have hc : ContinuousAt Ring.inverse (1:Square d).det := by
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (by simp)
  have hi := (continuousAt_matrix_inv _ hc).tendsto.comp hm
  have ha := (continuous_id.matrix_conjTranspose.tendsto P).comp hd
  have hl := (hd.mul hi).mul ha
  simp only [id_eq,inv_one,Matrix.mul_one,hp.hermitian,hp.idem] at hl
  exact ⟨hl,eventually_unit hm⟩

end BoundaryDomains.Payment
