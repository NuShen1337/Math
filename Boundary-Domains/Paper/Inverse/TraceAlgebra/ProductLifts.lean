import Paper.Inverse.TraceAlgebra.TraceRoundingLemmas

/-! # Exact unitary and projection representatives of quotient classes -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

theorem unitary_lift {X : Product ω} (hX : star X * X = 1) :
    ∃ A : SeqMat, quotient ω A = X ∧ ∀ n, A.val n ∈ unitary (Square n) := by
  obtain ⟨Y,rfl⟩ := quotient_onto _ X
  have h : null ω (star Y * Y - 1) := by
    apply (quotient_zero _).mp
    rw [map_sub,map_mul,← quotient_star,map_one,hX,sub_self]
  choose U hu he using fun n => round_unitary (Y.val n)
  let A : SeqMat := ⟨U,1,fun n => frame_contraction (Unitary.mem_iff.mp (hu n)).1⟩
  refine ⟨A,Eq.symm ((quotient_eq Y A).mpr ?_),hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => hs_nonneg _) he

theorem hermitian_lift {X : Product ω} (hX : star X = X) :
    ∃ A : SeqMat, quotient ω A = X ∧ ∀ n, (A.val n)ᴴ = A.val n := by
  obtain ⟨Y,rfl⟩ := quotient_onto _ X
  refine ⟨(2:ℂ)⁻¹ • (Y + star Y),?_,?_⟩
  · rw [map_smul,map_add,← quotient_star,hX,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  intro n
  change ((2:ℂ)⁻¹ • (Y.val n + (Y.val n)ᴴ))ᴴ = (2:ℂ)⁻¹ • (Y.val n + (Y.val n)ᴴ)
  rw [conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  simp

theorem projection_lift {X : Product ω} (hX : star X = X) (he : X * X = X) :
    ∃ A : SeqMat, quotient ω A = X ∧ ∀ n, IsProjection (A.val n) := by
  obtain ⟨Y,hY,hy⟩ := hermitian_lift hX
  have h : null ω (Y*Y-Y) := by
    apply (quotient_zero _).mp
    rw [map_sub,map_mul,hY,he,sub_self]
  choose P hp hP using fun n => round_selfadjoint (hy n)
  let A : SeqMat := ⟨P,1,fun n => (hp n).norm_le_one⟩
  refine ⟨A,Eq.trans (Eq.symm ((quotient_eq Y A).mpr ?_)) hY,hp⟩
  unfold null at h ⊢
  have hl := h.const_mul 4
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => hs_nonneg _) hP

theorem unitary_tuple {X : V → Product ω} (hx : ∀ v, X v ∈ unitary (Product ω)) :
    ∃ A : V → SeqMat, X = (fun v => quotient ω (A v)) ∧
      ∀ n, Feasible .complex (fun v => (A v).val n) := by
  choose A ha hu using fun v => unitary_lift (Unitary.mem_iff.mp (hx v)).1
  exact ⟨A,(funext ha).symm,fun n v => ⟨hu v n,fun _ _ => trivial⟩⟩

theorem unitary_image {A : SeqMat} (ω : Filter ℕ) (ha : ∀ n, A.val n ∈ unitary (Square n)) :
    quotient ω A ∈ unitary (Product ω) := by
  rw [Unitary.mem_iff,quotient_star,← map_mul,← map_mul,← map_one (quotient ω)]
  exact ⟨congrArg _ (Subtype.ext (funext fun n => (Unitary.mem_iff.mp (ha n)).1)),
    congrArg _ (Subtype.ext (funext fun n => (Unitary.mem_iff.mp (ha n)).2))⟩

end BoundaryDomains.Tracial
