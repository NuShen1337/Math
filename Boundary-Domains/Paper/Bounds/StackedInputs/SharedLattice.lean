import Paper.Bounds.LocalIndex.SmithIndex

/-! # Bounds for several maps tested on the same input -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

theorem index_power (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] :
    (inputs T p).index = p ^ length T p := by
  obtain ⟨_,D,_⟩ := diagonal_poles T
  exact (smith_index D p).2.1.trans (congrArg (p ^ ·) (smith_index D p).2.2.symm)

theorem shared_lattice {I : Type} [Fintype I] (T : I → Block ℚ d d)
    (p : ℕ) [hp : Fact p.Prime] :
    let H := ⨅ i, inputs (T i) p
    H.index ≠ 0 ∧
      (∀ x, x ∈ H ↔ ∀ i, ∃ y : Fin d → ℤ_[p], ∀ j, readQ (T i) p x j = (y j:ℚ_[p])) ∧
      univ.sup (fun i => length (T i) p) ≤ Nat.log p H.index ∧
      Nat.log p H.index ≤ ∑ i, length (T i) p := by
  have h0 : (⨅ i, inputs (T i) p).index ≠ 0 := by
    apply AddSubgroup.index_iInf_ne_zero
    intro i
    rw [index_power]
    exact pow_ne_zero _ hp.out.ne_zero
  refine ⟨h0,fun x => AddSubgroup.mem_iInf,?_,?_⟩
  · exact Finset.sup_le_iff.mpr fun i _ => Nat.log_mono_right (Nat.le_of_dvd
      (Nat.pos_of_ne_zero h0) (AddSubgroup.index_dvd_of_le (iInf_le _ i)))
  · have h := AddSubgroup.index_iInf_le (fun i => inputs (T i) p)
    simp only [index_power,Finset.prod_pow_eq_pow_sum] at h
    exact (Nat.log_mono_right h).trans_eq (Nat.log_pow hp.out.one_lt _)

end BoundaryDomains.Bounds.LocalIndex
