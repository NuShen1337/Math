import Theoretical.Foundations.RealSampling.MaximalSamples

/-! # The maximal subring is a field -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem cleared_samples (h : FaithfulSamples S) (A : S) {B : SamplePair}
    (hB : Approximates B) (hb : A.val*B = 1) :
    ∃ T : Subring SamplePair, FaithfulSamples T ∧ S ≤ T ∧ B ∈ T := by
  let T : Subring SamplePair := {
    carrier := {B | Approximates B ∧ ∃ n : ℕ, A.val^n * B ∈ S}
    zero_mem' := ⟨.zero,0,by simp⟩
    one_mem' := ⟨.one,0,by simp⟩
    neg_mem' := by
      rintro X ⟨hx,n,hn⟩
      exact ⟨hx.neg,n,by rw [mul_neg]; exact S.neg_mem hn⟩
    add_mem' := by
      rintro X Y ⟨hx,n,hn⟩ ⟨hy,m,hm⟩
      refine ⟨hx.add hy,n+m,?_⟩
      rw [mul_add,pow_add, mul_assoc (A.val^n) _ X]
      apply S.add_mem
      · rw [mul_left_comm]
        exact S.mul_mem (S.pow_mem A.property _) hn
      rw [mul_assoc]
      exact S.mul_mem (S.pow_mem A.property _) hm
    mul_mem' := by
      rintro X Y ⟨hx,n,hn⟩ ⟨hy,m,hm⟩
      refine ⟨hx.mul hy,n+m,?_⟩
      rw [pow_add,mul_mul_mul_comm]
      exact S.mul_mem hn hm }
  refine ⟨T,?_,fun X hx => ⟨(h X hx).1,0,by simpa using hx⟩,
    ⟨hB,1,by rw [pow_one,hb]; exact S.one_mem⟩⟩
  rintro X ⟨hx,n,hn⟩
  refine ⟨hx,fun hz => ?_⟩
  have h0 := (h _ hn).2 (by simp [hz])
  calc
    X = B^n * (A.val^n * X) := by rw [← mul_assoc,← mul_pow,mul_comm B,hb,one_pow,one_mul]
    _ = 0 := by rw [h0,mul_zero]

theorem maximal_samples_units (h : Maximal FaithfulSamples S) (A : S) : IsUnit A ∨ A = 0 := by
  by_cases ha : A.val.1 = 0
  · exact Or.inr (Subtype.ext ((h.1 _ A.property).2 ha))
  obtain ⟨B,hB,he⟩ := (h.1 _ A.property).1.invert ha
  obtain ⟨T,hT,hi,hu⟩ := cleared_samples h.1 A hB he
  have hm : B ∈ S := h.2 hT hi hu
  have hz : A * (⟨B,hm⟩ : S) = 1 := Subtype.ext he
  exact Or.inl ⟨⟨A,⟨B,hm⟩,hz,(mul_comm _ _).trans hz⟩,rfl⟩

abbrev sampleField (h : Maximal FaithfulSamples S) : Field S :=
  Field.ofIsUnitOrEqZero (maximal_samples_units h)

end BoundaryDomains.FiniteTest
