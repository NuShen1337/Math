import Statement.Foundations.RealSampling.SamplePairs

/-! # Convergent representatives and inverses away from zero -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem Approximates.constant (a : SampleReal) : Approximates (sampleConstant a) :=
  ⟨fun _ => a,rfl,tendsto_const_nhds⟩

theorem Approximates.one : Approximates 1 := by
  simpa only [map_one] using Approximates.constant 1

theorem Approximates.zero : Approximates 0 := by
  simpa only [map_zero] using Approximates.constant 0

theorem Approximates.add (h : Approximates A) (g : Approximates B) : Approximates (A+B) := by
  obtain ⟨a,ha,hl⟩ := h
  obtain ⟨b,hb,hk⟩ := g
  exact ⟨a+b,(Germ.coe_add _ _).trans (congrArg₂ (· + ·) ha hb),hl.add hk⟩

theorem Approximates.mul (h : Approximates A) (g : Approximates B) : Approximates (A*B) := by
  obtain ⟨a,ha,hl⟩ := h
  obtain ⟨b,hb,hk⟩ := g
  exact ⟨a*b,(Germ.coe_mul _ _).trans (congrArg₂ (· * ·) ha hb),hl.mul hk⟩

theorem Approximates.neg (h : Approximates A) : Approximates (-A) := by
  obtain ⟨a,ha,hl⟩ := h
  exact ⟨-a,(Germ.coe_neg _).trans (congrArg Neg.neg ha),hl.neg⟩

theorem Approximates.invert (h : Approximates A) (ha : A.1 ≠ 0) :
    ∃ B, Approximates B ∧ A*B = 1 := by
  obtain ⟨f,hf,ht⟩ := h
  refine ⟨pairedReal f⁻¹ A.1⁻¹,⟨f⁻¹,rfl,ht.inv₀ ha⟩,Prod.ext (mul_inv_cancel₀ ha) ?_⟩
  change A.2 * ((f⁻¹ : ℕ → SampleReal) : SampleGerm) = 1
  rw [← hf,← Germ.coe_mul,← Germ.coe_one,Germ.coe_eq]
  filter_upwards [ht.eventually_ne ha] with i hi
  exact mul_inv_cancel₀ (show f i ≠ 0 by intro h; exact hi (by simp [h]))

end BoundaryDomains.FiniteTest
