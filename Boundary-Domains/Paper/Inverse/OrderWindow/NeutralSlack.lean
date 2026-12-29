import Theoretical.Inverse.JointCosts.DyadicCosts
import Paper.Inverse.JointCosts.JointAssembly
import Paper.Inverse.OrderWindow.CostAtZero

/-! # The neutral graph and its cubic conversion with the same constant 1408 -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

open Factor

theorem neutral_slack (siegel : SiegelFourSquares) {α : ℚ} (ha : 0 < α) (hb : α < 1) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      (∀ n : ℕ, Reaches .rational A.Adj 0 ((Q:ℝ)-loss n) (704*2^n)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
        ∃ d : ℕ, Minimum F A.Adj z Q d ∧ c*z^(-(α:ℝ)) ≤ log d ∧
          log d ≤ C*z^(-(α:ℝ))) ∧
      ∀ F : Coeff, ∀ z : ℝ, 0 < z → ∃ d, Minimum F A.Adj z Q d ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ D, Minimum F A.Adj z (Q-ε) D ∧
          min (1/ε) (d:ℝ) ≤ D ∧ (D:ℝ) ≤ min (1408/ε) (d:ℝ) := by
  obtain ⟨p,l,hl,hp,hα⟩ := clock_ratio ha hb
  let L : Curve := ⟨p,l,hl,hp⟩
  obtain ⟨U,i,T,q,K,s,ht⟩ := Compiler.program_realization siegel (neutral p l)
  obtain ⟨hg,hl',hh⟩ := clock_component (L:=L) ht
  obtain ⟨Y,j,A,k,B,t,hc,hd,he,hf,hx,hy⟩ := regularize r hg hl'
  have hu (n : ℕ) : Reaches .rational A.Adj 0 (↑(q+k:ℕ)-loss n) (704*2^n) := by
    rw [Nat.cast_add,add_sub_right_comm]
    exact hf.build le_rfl hf.radius.le (hh n)
  obtain ⟨_,_,hs⟩ := profile_law hx.upper hy
  have hr := log_orders hs
  have hl₀ : exponent L.p L.q = (α:ℝ) := hα
  rw [hl₀] at hr
  refine ⟨Y,j,A,q+k,hc,hd,he,hu,hr,?_⟩
  intro F z hz
  obtain ⟨m,hm⟩ := attainable hs F hz
  obtain ⟨d,_,h⟩ := hm.exists_minimum
  refine ⟨d,h,?_⟩
  intro ε hε h₁
  obtain ⟨n,hn,h₂⟩ := choose_loss hε h₁
  refine two_tolerance h hε (lower_target (widen ((hu n).of_rational F) hz.le)
    (sub_le_sub_left hn _)) ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  convert mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 704) using 1
  ring

end BoundaryDomains.Joint
