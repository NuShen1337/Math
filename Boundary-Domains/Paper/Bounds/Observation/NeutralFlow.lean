import Paper.Bounds.FlowLimits.ObservationCost
import Paper.Inverse.OrderWindow.JointTheorem

/-! # The long observation law on the neutral graph of Volume II -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Filter Topology Real Joint

theorem neutral_observation (siegel : SiegelFourSquares) {α : ℚ}
    (ha : 0 < α) (hb : α < 1) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (G : SimpleGraph Y) (q : ℕ) (c b C : ℝ),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ r ≤ G.girth ∧ 0 < q ∧
      strict .rational G.Adj = q ∧ strict .complex G.Adj = q ∧ soft .complex G.Adj = q ∧
      0 < c ∧ 0 < b ∧ 0 < C ∧
      (∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff, envelope F G.Adj z = q ∧
        ∃ d : ℕ, Minimum F G.Adj z q d ∧ c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ b*z^(-(α:ℝ))) ∧
      ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ T : ℝ, 2 * log (log (1/η)) / ((α:ℝ)*η) ≤ T →
        leastOrder G.Adj T (q-η) ∈ observing G.Adj T (q-η) ∧
        1/(2*η) ≤ (leastOrder G.Adj T (q-η):ℝ) ∧ (leastOrder G.Adj T (q-η):ℝ) ≤ C/η := by
  obtain ⟨Y,i,G,q,_,_,hg,hd,hg',hr,hx,hs,hmiss,⟨C,hC,he⟩,⟨c,b,hc,hb',hh⟩,_⟩ :=
    joint_realization siegel (le_refl 0) isAlgebraic_zero (le_refl 0) isAlgebraic_zero ha hb r
  simp only [sub_zero] at hr hx
  have hq : 0 < q := by
    obtain ⟨P,_,hp⟩ := optimum_attained .complex G.Adj 1 le_rfl
    have h := (score_nonneg P).trans (hp.le.trans (hmiss .complex 1 one_pos))
    rw [hx,Nat.cast_one,div_one] at h
    exact Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  refine ⟨Y,i,G,q,c,b,C,hg,hd,hg',hq,hr,hx,hs _,hc,hb',hC,hh,
    observation_cost hq (by exact_mod_cast ha) hc ?_ ?_⟩
  · filter_upwards [Joint.positive,small one_pos] with η hη ht
    obtain ⟨d,hm,_,hu⟩ := he .complex η hη ht
    rw [hx] at hm
    exact ⟨d,hm.hit,hu⟩
  filter_upwards [Joint.positive,hh] with z hz ht m hm
  obtain ⟨d,hd,hl,_⟩ := (ht .complex).2
  rw [one_div,Real.inv_rpow hz.le,← Real.rpow_neg hz.le]
  exact hl.trans (log_le_log (Nat.cast_pos.mpr hd.hit.1) (by exact_mod_cast hd.lower m hm))

end BoundaryDomains.Bounds.Flow
