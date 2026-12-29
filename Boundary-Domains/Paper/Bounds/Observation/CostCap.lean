import Paper.Bounds.Observation.DecayBound
import Paper.Bounds.LayerPrice.StrictCharge
import Paper.Bounds.Observation.StartValue

/-! # Upper and lower estimates for the corrected supremum -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

variable [Nonempty V]

theorem corrected_upper (hL : ∀ v, ¬E v v) (ht : 1 ≤ T) :
    corrected E T ≤ strict .complex E + delta V T := by
  obtain ⟨v,_,_⟩ := trial_cap hL one_pos
  have hs : 0 ≤ strict .complex E := (score_nonneg _).trans
    (v.fits.le_optimum.trans (optimum_le_envelope _ _ v.order_pos le_rfl))
  have hs' : strict .complex E ≤ Fintype.card V := envelope_le le_rfl fun _ _ P _ => score_le P
  refine csSup_le ⟨_,v,rfl⟩ ?_
  rintro _ ⟨u,rfl⟩
  exact u.upper ht hs hs' fun _ hm _ => optimum_le_envelope _ _ hm le_rfl

omit [Nonempty V] in
theorem Trial.le_corrected (v : Trial E) (ht : 0 ≤ T) : v.adjusted T ≤ corrected E T := by
  refine le_csSup ⟨Fintype.card V,?_⟩ ⟨v,rfl⟩
  rintro _ ⟨u,rfl⟩
  have hn := u.penalty_nonneg ht
  apply (div_le_iff₀ (by positivity : 0 < 1+u.penalty T)).mpr
  exact (u.toRun.bounds ht).2.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right hn))

omit [Nonempty V] in
theorem Trial.lower (v : Trial E) (ht : 0 ≤ T) :
    score v.initial - score v.initial*v.penalty T ≤ corrected E T := by
  have hs := score_nonneg v.initial
  have hn := v.penalty_nonneg ht
  apply le_trans _ (v.le_corrected ht)
  apply (le_div_iff₀ (by positivity : 0 < 1+v.penalty T)).mpr
  apply le_trans _ (v.toRun.bounds ht).1
  linarith [mul_nonneg hs (sq_nonneg (v.penalty T))]

end BoundaryDomains.Bounds.Budget
