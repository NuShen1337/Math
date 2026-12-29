import Theoretical.Foundations.FiberWindow.CliqueSpan
import Statement.Foundations.FiberWindow.WindowValues
import Theoretical.Foundations.Alternation.FiberSums

/-! # Folding every fiber at fixed order and fixed coefficients -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

open Saturation

variable {M : Table V d}

theorem bounded_span {s : Finset V} (h : Controlled s M z)
    (hf : ∀ i ∈ s, Entries F (M i)) (hz : 0 ≤ z) (hl : s.card ≤ L)
    (hs : ((L:ℝ)-1)*z < 1) :
    ∃ Q : Square d, IsProjection Q ∧ Entries F Q ∧
      Q.rank = ∑ i ∈ s, (M i).rank ∧ (∀ i ∈ s, Q*M i = M i) ∧
      ∀ (A : Square d) (t : ℝ), 0 ≤ t → (∀ i ∈ s, ‖M i*A‖^2 ≤ t) →
        ‖Q*A‖^2 ≤ ((L:ℝ)/(1-((L:ℝ)-1)*z))*t := by
  have hn : (s.card:ℝ) ≤ L := by exact_mod_cast hl
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hn 1) hz
  obtain ⟨R,hr,he,hc,hu,hb⟩ := clique_span h hf hz (hm.trans_lt hs)
  refine ⟨R,hr,he,hc,hu,?_⟩
  intro X u hu' hx
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hs),mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) (sq_nonneg _)).trans
    ((hb X u hu' hx).trans (mul_le_mul_of_nonneg_right hn hu'))

theorem fold_at_window [Fintype V] [Fintype W] (f : Gᶜ →g Hᶜ) (hp : Fits F G.Adj z M)
    (hz : 0 ≤ z) (hl : ∀ i, (fiber f i).card ≤ L) (hs : ((L:ℝ)-1)*z < 1) :
    ∃ R : Table W d, Fits F H.Adj ((L:ℝ)*z/(1-((L:ℝ)-1)*z)) R ∧
      (∀ i, (R i).rank = ∑ v ∈ fiber f i, (M v).rank) ∧
      (∀ i, ∀ v ∈ fiber f i, R i*M v = M v) ∧ totalRank R = totalRank M := by
  have hc (i : W) : Controlled (fiber f i) M z :=
    ⟨fun v _ => hp.proj v,fun u hu v hv e => hp.edge u v (fiber_pair f hu hv e)⟩
  choose R hr hf hn hx ht using fun i =>
    bounded_span (hc i) (fun v _ => hp.coeff v) hz (hl i) hs
  refine ⟨R,⟨hr,hf,?_⟩,hn,hx,?_⟩
  · intro i j he
    let k := (L:ℝ)/(1-((L:ℝ)-1)*z)
    have hk : 0 ≤ k := div_nonneg (by positivity) (sub_nonneg.mpr hs.le)
    have hu (u) (hu : u ∈ fiber f i) : ‖M u*R j‖^2 ≤ k*z^2 := by
      rw [norm_reverse (hp.proj _) (hr _)]
      refine ht j _ (z^2) (sq_nonneg _) ?_
      intro v hv
      exact pow_le_pow_left₀ (norm_nonneg _) (hp.edge v u (fiber_edge f he.symm hv hu)) 2
    have hh := ht i (R j) (k*z^2) (mul_nonneg hk (sq_nonneg _)) hu
    have h₂ : ‖R i*R j‖^2 ≤ (k*z)^2 := by
      rw [mul_pow,sq k,mul_assoc]
      exact hh
    rw [← div_mul_eq_mul_div]
    exact le_of_sq_le_sq h₂ (mul_nonneg hk hz)
  · exact (sum_congr rfl fun i _ => hn i).trans (sum_fiberwise univ f (fun v => (M v).rank))

end BoundaryDomains.Flips
