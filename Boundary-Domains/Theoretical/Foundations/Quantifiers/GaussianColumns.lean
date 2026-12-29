import Theoretical.Foundations.Coefficients.Density
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Approximating a column basis over the Gaussian rationals -/

noncomputable section
namespace BoundaryDomains

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {ι : Type}

theorem gaussian_columns (B : Matrix (Fin d) ι ℂ) :
    ∃ A : ℕ → Matrix (Fin d) ι ℂ, Tendsto A atTop (𝓝 B) ∧
      ∀ n i j, Coeff.gaussian.admits (A n i j) := by
  choose a _ _ ha using fun i j => Real.exists_seq_rat_strictMono_tendsto (B i j).re
  choose b _ _ hb using fun i j => Real.exists_seq_rat_strictMono_tendsto (B i j).im
  refine ⟨fun n => Matrix.of fun i j => (a i j n : ℂ) + (b i j n : ℂ) * Complex.I, ?_,
    fun n i j => ⟨a i j n,b i j n,rfl⟩⟩
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hr := (Complex.continuous_ofReal.tendsto _).comp (ha i j)
  have hi := (Complex.continuous_ofReal.tendsto _).comp (hb i j)
  simpa only [Function.comp_def,Complex.ofReal_ratCast,Complex.re_add_im,Matrix.of_apply]
    using hr.add (hi.mul_const Complex.I)

theorem rectangular_mul_limit {α β γ : Type} [Fintype β]
    {A : ℕ → Matrix α β ℂ} {B : ℕ → Matrix β γ ℂ} {a : Matrix α β ℂ} {b : Matrix β γ ℂ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => A n * B n) atTop (𝓝 (a*b)) := by
  have hc : Continuous (fun q : Matrix α β ℂ × Matrix β γ ℂ => q.1 * q.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hl := (hc.tendsto (a,b)).comp (ha.prodMk_nhds hb)
  exact hl

theorem column_projection_tendsto [Fintype ι] [DecidableEq ι]
    {B : Matrix (Fin d) ι ℂ} (h : IsUnit (Bᴴ * B).det) {A : ℕ → Matrix (Fin d) ι ℂ}
    (ha : Tendsto A atTop (𝓝 B)) :
    Tendsto (fun n => columnProjection (A n)) atTop (𝓝 (columnProjection B)) ∧
      ∀ᶠ n in atTop, IsUnit ((A n)ᴴ * A n).det := by
  have hat : Tendsto (fun n => (A n)ᴴ) atTop (𝓝 Bᴴ) :=
    (continuous_id.matrix_conjTranspose.tendsto B).comp ha
  have hg := rectangular_mul_limit hat ha
  have hi : ContinuousAt Ring.inverse (Bᴴ * B).det := by
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h.ne_zero
  have hgi := (continuousAt_matrix_inv _ hi).tendsto.comp hg
  refine ⟨rectangular_mul_limit (rectangular_mul_limit ha hgi) hat, ?_⟩
  have hd := (continuous_id.matrix_det.tendsto _).comp hg
  exact (hd.eventually_ne h.ne_zero).mono fun _ hn => isUnit_iff_ne_zero.mpr hn

end BoundaryDomains
