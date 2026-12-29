import Theoretical.Bounds.SpectralBounds.PositiveCut
import Theoretical.Bounds.SpectralBounds.GramCoordinates
import Theoretical.Bounds.Heights.MovingSpectrum
import Theoretical.Bounds.ExactTests.ExactGram

/-! # Finite counts, ranks, and the two normalizations -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem above_zero (h : H.PosSemidef) : above h 0 = H.rank := by
  obtain ⟨B,_,hc,hr⟩ := truncate h (le_refl 0)
  rw [← hr,sub_eq_zero.mp (norm_le_zero_iff.mp hc)]

theorem cut_factor (h : H.PosSemidef) (ht : 0 ≤ t) :
    ∃ Y : Block ℂ (above h t) n, ‖Yᴴ*Y - H‖ ≤ t := by
  obtain ⟨B,hb,hc,hr⟩ := truncate h ht
  rw [← hr]
  obtain ⟨X,hX⟩ := rank_factor hb
  exact ⟨Xᴴ,by rw [conjTranspose_conjTranspose,← hX,norm_sub_rev]; exact hc⟩

theorem above_pos (g : Gram F E) (ht : t < 1) : 0 < above g.psd t := by
  by_contra! hn
  have hx (i : Fin g.size) : g.psd.isHermitian.eigenvalues i ≤ t := by
    have h0 := Nat.eq_zero_of_le_zero hn
    by_contra! hf
    have hp : 0 < above g.psd t :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hf⟩⟩
    omega
  let a := LogPotential.read g.psd g.positive (trace_size g)
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => hx i
  change ∑ i, a.value i ≤ ∑ _i : Fin g.size, t at hc
  rw [a.trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  exact (mul_lt_of_lt_one_right (LogPotential.width_pos a) ht).not_ge hc

theorem zero_fraction (g : Gram F E) (t : ℝ) :
    LogPotential.mass t (LogPotential.read g.psd g.positive (trace_size g)) = fraction g t := by
  let e := g.psd.isHermitian.eigenvalues
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => e i ≤ t)
  simp only [not_le,Finset.card_univ,Fintype.card_fin] at hs
  change (∑ i, if e i ≤ t then (1:ℝ) else 0) / g.size = 1 - (above g.psd t:ℝ)/g.size
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,eq_sub_iff_add_eq,
    ← add_div,← Nat.cast_add]
  have he : (Finset.univ.filter fun i => e i ≤ t).card + above g.psd t = g.size := hs
  rw [he,div_self (Nat.cast_ne_zero.mpr g.positive.ne')]

theorem inverse_fraction (g : Gram F E) (t : ℝ) :
    1/(1 - fraction g t) = ratio g t := by
  rw [fraction,sub_sub_cancel,one_div,inv_div,ratio]

theorem fraction_lt (g : Gram F E) (ht : t < 1) : fraction g t < 1 := by
  exact sub_lt_self _ (div_pos (Nat.cast_pos.mpr (above_pos g ht)) (Nat.cast_pos.mpr g.positive))

end BoundaryDomains.Bounds.Spectral
