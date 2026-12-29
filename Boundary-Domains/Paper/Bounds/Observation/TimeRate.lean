import Paper.Bounds.Observation.CostCap

/-! # A fixed cap stabilizes at a positive window and gives a square-root rate -/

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

theorem cap_window (E : V → V → Prop) (hd : 0 < d) :
    ∃ z : ℝ, 0 < z ∧ ∀ m, 0 < m → m ≤ d →
      optimum .complex E m z ≤ optimum .complex E m 0 := by
  obtain ⟨z,hz,he⟩ := bounded_window E d (show 0 < 1/(2*(d:ℝ)) by positivity)
  refine ⟨z,hz,fun m hm hmd => ?_⟩
  obtain ⟨P,_,hp⟩ := optimum_attained .complex E m hz.le
  obtain ⟨Q,_,hq⟩ := optimum_attained .complex E m (le_refl 0)
  have h := he z hz.le le_rfl m hm hmd
  rw [← hp,← hq,score,score,← sub_div,div_le_iff₀ (by positivity)] at h
  have hl : (totalRank P:ℝ)-totalRank Q < 1 :=
    h.trans_lt (by rw [one_div,inv_mul_lt_iff₀ (by positivity),mul_one]
                   linarith [show (m:ℝ) ≤ d by exact_mod_cast hmd,show (0:ℝ)<d by positivity])
  have hh : totalRank P ≤ totalRank Q := by
    have h' : (totalRank P:ℝ) < (totalRank Q:ℝ)+1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  rw [← hp,← hq,score,score]
  gcongr

variable [Nonempty V]

theorem cap_rate (v : Trial E) (hv : v.order ≤ d)
    (he : score v.initial = capped .complex E d 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → capped .complex E d 0-K/Real.sqrt T ≤ corrected E T := by
  obtain ⟨z,hz,hw⟩ := cap_window E (v.order_pos.trans_le hv)
  have hcap : capped .complex E v.order z ≤ score v.initial := by
    rw [he]
    exact capped_le v.order_pos fun m hm hmv => (hw m hm (hmv.trans hv)).trans
      (optimum_le_capped _ _ le_rfl hm (hmv.trans hv))
  let R := (totalRank v.initial:ℝ)
  let b := Real.log (1+1/z)
  have hr : 0 < R := by unfold R; exact_mod_cast v.positive
  have hb : 0 ≤ b := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hs := score_nonneg v.initial
  refine ⟨score v.initial*(4*v.order*Real.sqrt (R*b)/R),by positivity,fun T ht => ?_⟩
  have ht' : 0 < T := by linarith
  have ha := average_bound v.fits v.solves v.proj v.ranks v.positive hz ht'
  have hb' : average v.initial v.path T-score v.initial ≤ b/T := by unfold b; linarith
  have hu : v.penalty T ≤ 4*v.order*Real.sqrt (R*b)/R/Real.sqrt T := by
    apply (v.decay ht).trans
    have hm := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb' hr.le)
    rw [← mul_div_assoc,Real.sqrt_div (by positivity)] at hm
    change 4*v.order*Real.sqrt (R*_)/R ≤ _
    rw [div_right_comm,mul_div_assoc _ _ (Real.sqrt T)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hr.le
  rw [← he,mul_div_assoc]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hu hs) _).trans (v.lower ht'.le)

end BoundaryDomains.Bounds.Budget
