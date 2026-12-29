import Paper.Inverse.EffectiveProgram.DegreeCompiler
import Paper.Inverse.OrderWindow.NeutralSlack

/-! # The neutral estimate at the computed quota -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Clock Joint Real Filter Topology
open scoped Classical

theorem clock_quota (siegel : Factor.SiegelFourSquares) {α : ℚ}
    (ha : 0 < α) (hb : α < 1) (r : ℕ) :
    let Z := (clockInput α).cubic r
    Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
      (∀ n : ℕ, Reaches .rational Z.1.G.Adj 0 ((Z.2:ℝ)-loss n) (704*2^n)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
        ∃ d : ℕ, Minimum F Z.1.G.Adj z Z.2 d ∧ c*z^(-(α:ℝ)) ≤ log d ∧
          log d ≤ C*z^(-(α:ℝ))) ∧
      ∀ F : Coeff, ∀ z : ℝ, 0 < z → ∃ d, Minimum F Z.1.G.Adj z Z.2 d ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ D, Minimum F Z.1.G.Adj z (Z.2-ε) D ∧
          min (1/ε) (d:ℝ) ≤ D ∧ (D:ℝ) ≤ min (1408/ε) (d:ℝ) := by
  obtain ⟨hq,hp,he⟩ := Clock.clock_parameters ha hb
  let L : Curve := ⟨(1-α).den,(1-α).num.toNat,hq,hp⟩
  let A := clockInput α
  let Z := A.cubic r
  obtain ⟨_,_,hA⟩ := (A.build_spec siegel).1
  obtain ⟨hc,hd,hg,⟨_,_,ht⟩,_⟩ := A.diagram.cubic_spec r
  obtain ⟨h₁,h₂,hh⟩ := clock_component (L := L) hA
  have hx := h₁.layer.shift ht
  have hy := lower_shift h₂ ht
  have hu (n : ℕ) : Reaches .rational Z.1.G.Adj 0 ((Z.2:ℝ)-loss n) (704*2^n) := by
    change Reaches .rational (A.diagram.cubic r).1.G.Adj 0
      (↑(A.quota+(A.diagram.cubic r).2)-loss n) _
    rw [Nat.cast_add,add_sub_right_comm]
    exact ht.build le_rfl ht.radius.le (hh n)
  obtain ⟨_,_,hs⟩ := profile_law hx.upper hy
  have hr := log_orders hs
  rw [show exponent L.p L.q = (α:ℝ) from he] at hr
  refine ⟨hc,hd,hg,hu,hr,?_⟩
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

end BoundaryDomains.CodeGraph
