import Theoretical.Bounds.DoubleWidths.RationalBlocks
import Paper.Bounds.Spectra.GramBase

/-! # A rational positive definite Gram matrix with exactly doubled widths -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks Reduction
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem prescribed_widths (g : Gram .complex E) (hL : ∀ i, ¬E i i) (ht : 0 < t) :
    ∃ j : Gram .rational E, j.size = g.size + g.size ∧
      (∀ v, j.widths v = 2*g.widths v) ∧ j.mat.PosDef ∧
      (∃ m, ∃ Y : Block ℂ m j.size, (∀ a b, Coeff.rational.admits (Y a b)) ∧ Yᴴ * Y = j.mat) ∧
      above j.psd t ≤ 2 * above g.psd (t/2) ∧ fraction g (t/2) ≤ fraction j t := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (0:ℝ) < t/4 by positivity)
  have h := realified_positive g.psd
  obtain ⟨L,hl,hr,he,hz,ho⟩ := rational_close h.isHermitian (realified_real g.mat) (half_pos hq)
  have hp := regular_positive h hl hq he
  let J : Gram .rational E := {
    size := g.size + g.size
    positive := add_pos g.positive g.positive
    widths := fun v => g.widths v + g.widths v
    labels := doubleLabels g.labels
    mat := regular (q:ℝ) L
    psd := hp.posSemidef
    entries := regular_rational hr
    identity := fun v => regular_identity hq hz ho v (doubled_identity v (g.identity v))
    edges := fun v u huv => regular_zero hz (fun hh => hL u (hh ▸ huv))
      (doubled_zero v u (g.edges v u huv)) }
  have hb : above J.psd t ≤ 2 * above g.psd (t/2) := by
    rw [Nat.mul_comm]
    exact (regular_shift hp.posSemidef h hq hq' he).trans (realified_above g.psd (half_pos ht).le)
  refine ⟨J,rfl,fun _ => (two_mul _).symm,hp,field_factor J.psd J.entries,hb,?_⟩
  unfold fraction
  apply sub_le_sub_left
  have hs : J.size = 2*g.size := (two_mul _).symm
  rw [congrArg (fun n : ℕ => (n:ℝ)) hs,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (2*(above g.psd (t/2):ℝ))/(2*(g.size:ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    _ = _ := mul_div_mul_left _ _ (by norm_num)

end BoundaryDomains.Bounds.Spectral
