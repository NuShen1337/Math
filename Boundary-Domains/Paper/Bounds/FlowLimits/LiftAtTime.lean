import Paper.Bounds.FlowLimits.Starts
import Paper.Bounds.Flow.LiftPacking
import Theoretical.Bounds.StabilityFlow.ValueDistance
import Theoretical.Bounds.StabilityFlow.EmbedPaths

/-! # Strict trajectories from positive-window packings at a prescribed time -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem approximate_start (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u)
    (hΔ : ∀ u, Spectral.degree E u ≤ Δ) (hd : 0 < d) (hz : 0 < z)
    (hp : Fits .complex E z P) (hr : 0 < totalRank P) (ht : 0 ≤ T) :
    ∃ v : Run E, v.order = d + totalRank P ∧
      score P ≤ v.reading T + 4 * Fintype.card V * Real.exp (5 * Fintype.card V * T) *
        ((Δ:ℝ)*z + Real.sqrt (2*Δ*z)) := by
  obtain ⟨Q,hq,he⟩ := global_path hp.proj
  obtain ⟨S,hS,_,hh,hc⟩ := lift_packing hL hs hΔ hz hp
  obtain ⟨U,hu,hf⟩ := global_path hS.proj
  let n := totalRank P
  let v : Run E := ⟨d+n,S,U,by omega,hh.symm ▸ hr,hS,hu,
    fun t h i => (hf t h i).1,fun t h i => (hf t h i).2⟩
  refine ⟨v,rfl,?_⟩
  have hh₁ := extend_rank n hp.proj
  have hh₂ := extend_rank n (fun i => (he T ht i).1)
  have hk₁ : totalRank (Q T) = totalRank P := sum_congr rfl fun i _ => (he T ht i).2
  have hk₂ : totalRank (U T) = totalRank S := sum_congr rfl fun i _ => (hf T ht i).2
  have h := reading_distance (extend_path n hq) hu
    (fun t h i => (extend_projection n (he t h i).1).1)
    (fun t h i => (hf t h i).1) (by rwa [hh₁]) (hh.trans hh₁.symm)
    (hh₂.trans (hk₁.trans hh₁.symm)) hk₂ ht
  rw [extend_value n hp.proj] at h
  have hb : ‖(fun i => extend n (P i)) - S‖ ≤ 2*((Δ:ℝ)*z + Real.sqrt (2*Δ*z)) := by
    rw [norm_sub_rev,pi_norm_le_iff_of_nonneg (by positivity)]
    exact hc
  have h₀ := (rank_bounds hd hr (fun i => (he T ht i).1) (fun i => (he T ht i).2)).1
  refine h₀.trans (sub_le_iff_le_add'.mp (((le_abs_self _).trans h).trans ?_))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
    (Real.exp_pos _).le) (by positivity)).trans (le_of_eq ?_)
  ring

end BoundaryDomains.Bounds.Flow
