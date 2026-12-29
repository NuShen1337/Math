import Paper.Inverse.Phases.CompositePhase
import Theoretical.Inverse.PhaseRates.ShortBound

/-! # The logarithmic dimension bound for the unit program -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

open Program RankCost

theorem window_order (p : ℕ) [Fact p.Prime] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ m d : ℕ, 0 < m ∧ available p m d ∧
      10*Real.pi/(m:ℝ) ≤ t ∧ log (d:ℝ) ≤ factor p * rate t := by
  filter_upwards [order_log p,scaled_error p] with t hl he
  let s := pool p (cutoff t) \ ∅
  have h := prime_product (p:=p) s (fun i hi => by
    have hs := pool_spec.mp (mem_sdiff.mp hi).1
    exact ⟨hs.2.1,hs.2.2.2⟩)
  exact ⟨_,_,remaining_positive p (cutoff t) ∅,h,he ∅ (by simp),
    hl _ (h 1 (one_pow _)).1 (period_product_le p (cutoff t) ∅)⟩

theorem period_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate t ∧
      ∃ (T U V : RootTable.Table d) (Z : Square d), Links T U V ∧
        T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
        (∀ g, (T g).val ∈ unitary (Square d) ∧ (U g).val ∈ unitary (Square d) ∧
          (V g).val ∈ unitary (Square d)) ∧ Z ∈ unitary (Square d) ∧
        Z = phase T U V ∧ ‖quartic Z‖ ≤ t := by
  have : Fact Order.Prime := ⟨Forms.characteristic_prime⟩
  refine ⟨factor Order,factor_pos _,?_⟩
  filter_upwards [window_order Order] with t ht
  obtain ⟨m,d,hm,h,he,hl⟩ := ht
  obtain ⟨ξ,hξ,hq⟩ := small_scalar m hm
  have hx := h ξ hξ
  have : NeZero d := ⟨hx.1.ne'⟩
  obtain ⟨T,U,V,hT,h₁,h₂,h₃,hc,hu,hp⟩ := hx.tables
  refine ⟨d,hx.1,hl,T,U,V,ξ.val • (1 : Square d),hT,h₁,h₂,h₃,hc,hu,?_,hp.symm,?_⟩
  · constructor
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.1,one_smul]
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.2,one_smul]
  · exact (scalar_residual (d:=d) _).trans_le (hq.trans he)

theorem unit_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate t ∧
        ∃ X : BoundaryDomains.Table (Register 2 718) d, Feasible .complex X ∧
          ∀ j, ‖eval X (unitProgram j)‖ ≤ t := by
  have : Fact Order.Prime := ⟨Forms.characteristic_prime⟩
  refine ⟨factor Order,factor_pos _,?_⟩
  filter_upwards [window_order Order] with t ht
  obtain ⟨m,d,hm,h,he,hl⟩ := ht
  obtain ⟨hd,X,hX,hw⟩ := available_assignment hm h unitCopies 2
  exact ⟨d,hd,hl,X,hX,fun j => (hw j).trans he⟩

end BoundaryDomains.Phase
