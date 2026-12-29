import Theoretical.Inverse.MovingForms.MovingForm
import Theoretical.Inverse.Profiles.SlowStep
import Theoretical.Inverse.Clocks.ClockSpectrum
import Mathlib.Tactic.Module

/-! # A variational upper comparison through a supporting line -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem affine_order (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin d)
    (ht : 0 ≤ t) (h : A ≤ t • B + x • (1 : Square d)) :
    values ha i ≤ t*values hb i+x := by
  have hm : Monotone (fun j => t*values hb j+x) :=
    fun _ _ he => add_le_add_left (mul_le_mul_of_nonneg_left (values_mono hb he) ht) _
  refine sorted_le (U:=ha.eigenvectorUnitary) (V:=hb.eigenvectorUnitary)
    (values_mono ha) hm ?_ i
  rwa [← represent ha,form_add,form_real,form_const,← represent hb]

theorem arc_ceiling (hR : 0 ≤ R) (hR' : R ≤ 1) (hH : H ≤ 1)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    reading L.p L.q R H ≤ L.arc r • (1 : Square d) +
      L.speed r • (R^L.p - r • (1 : Square d)) := by
  obtain ⟨U,f,hf,hp,hq⟩ := L.power_frame hR hR'
  have hh := star_left_conjugate_le_conjugate hH (R^L.p)
  rw [show star (R^L.p) = R^L.p from (hR.posSemidef.isHermitian.pow _).eq,Matrix.mul_one] at hh
  have hm := form_mono (U:=U) (fun i => L.arc_tangent (hf i) hr)
  have hs : form U (fun i => L.arc (f i)) = L.a • R^L.q + L.b • (R^L.p * R^L.p) := by
    unfold arc
    rw [form_add,form_real,form_real,form_pow,sq,← hp,← hq]
  rw [hs,form_add,form_const,form_real,form_sub,form_const,← hp] at hm
  exact (add_le_add le_rfl (smul_le_smul_of_nonneg_left hh L.b_pos.le)).trans hm

theorem affine_line {S : Square d} (hx : 0 < x)
    (h : A ≤ y • (1 : Square d) + x • (S-r • (1 : Square d))) :
    A - L.c • S ≤ (1-L.c/x) • A + (L.c/x*y-L.c*r) • (1 : Square d) := by
  have he := smul_le_smul_of_nonneg_left h (div_nonneg L.c_pos.le hx.le)
  rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hx.ne',smul_sub,smul_smul] at he
  rw [sub_smul,one_smul,sub_smul]
  apply sub_nonneg.mp
  have hh := sub_nonneg.mpr he
  convert hh using 1
  abel

theorem upper_moving (hR : 0 ≤ R) (hR' : R ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1)
    (hy : (reading L.p L.q R H).IsHermitian)
    (hf : (nextReading L.p L.q R H).IsHermitian) (i : Fin d) :
    values hf i ≤ L.slow (values hy i) := by
  obtain ⟨h₁,h₂,h₃⟩ := clock_positive L.hq L.hp.le hR hR' hH hH'
  have hi := value_window (h₁.trans h₂) h₃ i
  rcases hi.1.eq_or_lt with he|hl
  · have hh := values_le hf hy h₂ i
    change 0 = values hy i at he
    rw [← he,L.slow_zero]
    exact hh.trans he.ge
  have hs := L.site_positive ⟨hl,hi.2⟩
  obtain ⟨hu,he⟩ := L.site_spec hi
  have hk : L.site (values hy i) ∈ Set.Ioc (0:ℝ) 1 := ⟨hs,hu.2⟩
  have hx := L.speed_gt hk
  have hp := L.c_pos.trans hx
  have heq := L.affine_line hp (L.arc_ceiling hR hR' hH' hk)
  have ht := sub_nonneg.mpr ((div_le_one hp).mpr hx.le)
  have ha := affine_order hf hy i ht heq
  rw [he] at ha
  unfold slow
  linarith

end BoundaryDomains.Clock.Curve
