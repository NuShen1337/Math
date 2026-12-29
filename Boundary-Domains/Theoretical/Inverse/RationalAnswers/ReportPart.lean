import Statement.Inverse.RewardModel.Measuring

/-! # A finite family of orthogonal projections and its sum -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

variable {s : Finset I} {f : I → Square d}

theorem Resolved.fixed (h : Resolved s f) {i : I} (hi : i ∈ s) :
    (∑ j ∈ s, f j)*f i=f i := by
  rw [Finset.sum_mul,sum_eq_single_of_mem i hi (fun j hj e => h.apart j hj i hi e),
    (h.proj i hi).idem]

theorem Resolved.total (h : Resolved s f) : IsProjection (∑ i ∈ s, f i) := by
  refine ⟨?_,?_⟩
  · rw [conjTranspose_sum]
    exact sum_congr rfl fun i hi => (h.proj i hi).hermitian
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => h.fixed hi

theorem Resolved.orth (h : Resolved s f) {i : I} (hi : i ∈ s)
    (hp : IsProjection P) (he : (∑ j ∈ s, f j)*P=0) :
    f i*P=0 ∧ P*f i=0 := by
  have hv := congrArg Matrix.conjTranspose (h.fixed hi)
  rw [conjTranspose_mul,(h.proj i hi).hermitian,h.total.hermitian] at hv
  have hz : f i*P=0 := by rw [← hv,Matrix.mul_assoc,he,Matrix.mul_zero]
  have hu := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,(h.proj i hi).hermitian,hp.hermitian,conjTranspose_zero] at hu
  exact ⟨hz,hu⟩

theorem Resolved.insert {i : I} (hi : i ∉ s) (h : Resolved s f)
    (hp : IsProjection P) (he : (∑ j ∈ s, f j)*P=0) :
    Resolved (insert i s) (Function.update f i P) := by
  refine ⟨?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa using hp
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact h.proj j hj
  · intro j hj k hk hjk
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
    · exact (hjk rfl).elim
    · rw [Function.update_self,Function.update_of_ne hjk.symm]
      exact (h.orth hk' hp he).2
    · rw [Function.update_self,Function.update_of_ne hjk]
      exact (h.orth hj' hp he).1
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj' hi),
        Function.update_of_ne (ne_of_mem_of_not_mem hk' hi)]
      exact h.apart _ hj' _ hk' hjk

end BoundaryDomains.Payment
