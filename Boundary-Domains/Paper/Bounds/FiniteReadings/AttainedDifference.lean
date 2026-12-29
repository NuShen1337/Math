import Theoretical.Bounds.FiniteReadings.TimeConstants
import Paper.Bounds.FiniteReadings.OneRead

/-! # The difference between the two finite-time optima on a fixed graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Flow Spectral
variable {V : Type} [Fintype V] [Nonempty V] {z : ℝ}

theorem attained_difference (H : SimpleGraph V) (hz : 0 < z)
    (hw : envelope .complex H.Adj z = soft .complex H.Adj)
    {d : ℕ} (hd : 0 < d) (ho : optimum .complex H.Adj d 0 = strict .complex H.Adj) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      |unadjusted H.Adj T - corrected H.Adj T -
        (soft .complex H.Adj - strict .complex H.Adj)| ≤ C / Real.sqrt T := by
  have hL : ∀ v, ¬ H.Adj v v := fun v => H.loopless.irrefl v
  have hS : ∀ u v, H.Adj u v → H.Adj v u := fun _ _ h => h.symm
  obtain ⟨hs,hy⟩ := finite_time_estimates hL hS hz hw
  obtain ⟨P,hp,he,_⟩ := positive_optimizer .complex hL hd (le_refl 0)
  obtain ⟨K,hK,hk⟩ := (hy d hd P hp (he.trans ho)).1
  let a := Real.log (1+1/z)
  let b := 1+2*Real.sqrt (1+5*(Fintype.card V:ℝ)^2)
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 ≤ a := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨K+a+b,by positivity,fun T hT => ?_⟩
  obtain ⟨hl,hu,hr⟩ := hs T hT
  have hr' := hr.trans (add_le_add le_rfl (delta_upper V hT))
  have hm := hk T hT
  have htt : 0 < T := by linarith
  have ht' : a/T ≤ a/Real.sqrt T :=
    div_le_div_of_nonneg_left ha (Real.sqrt_pos.mpr htt) (sqrt_linear hT)
  have hp' : 0 ≤ b/Real.sqrt T := by positivity
  have ha' : 0 ≤ a/Real.sqrt T := by positivity
  have hk' : 0 ≤ K/Real.sqrt T := by positivity
  rw [add_div,add_div,abs_le]
  change unadjusted H.Adj T ≤ soft .complex H.Adj+a/T at hu
  change corrected H.Adj T ≤ strict .complex H.Adj+b/Real.sqrt T at hr'
  constructor <;> linarith

theorem scalar_difference (G : SimpleGraph V) (hz : 0 < z)
    (hw : envelope .complex G.Adj z = soft .complex G.Adj)
    (ho : optimum .complex G.Adj 1 0 = strict .complex G.Adj) :
    ∀ T : ℝ, 1 ≤ T →
      soft .complex G.Adj - strict .complex G.Adj - delta V T ≤
        unadjusted G.Adj T - corrected G.Adj T ∧
      unadjusted G.Adj T - corrected G.Adj T ≤
        soft .complex G.Adj - strict .complex G.Adj + Real.log (1+1/z)/T := by
  have hL : ∀ v, ¬ G.Adj v v := fun v => G.loopless.irrefl v
  have hS : ∀ u v, G.Adj u v → G.Adj v u := fun _ _ h => h.symm
  obtain ⟨ht,hs⟩ := finite_time_estimates hL hS hz hw
  obtain ⟨P,hp,he,_⟩ := positive_optimizer .complex hL Nat.one_pos (le_refl 0)
  have hm := he.trans ho
  have hj := (hs 1 Nat.one_pos P hp hm).2 (hm ▸ scalar_balanced hp.proj)
  intro T hT
  obtain ⟨hl,hu,hr⟩ := ht T hT
  have hd' := hj T hT
  constructor <;> linarith

end BoundaryDomains.Bounds.Budget
