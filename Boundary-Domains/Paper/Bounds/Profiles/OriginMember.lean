import Paper.Bounds.Profiles.TwoLosses

/-! # The zero table in the region of attainable limits -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Finset Filter Topology
open scoped Classical ComplexOrder

open Plateau
variable {V : Type*} [Fintype V]

theorem origin_member (E : V → V → Prop) : (0,0) ∈ region E := by
  have hp : Fits .complex E 0 (0 : Table V 1) := fits_zero _ _ _ le_rfl
  refine region_iff.mpr ⟨fun _ => 1,fun _ => 0,fun _ => Nat.one_pos,fun _ => hp.proj,?_,?_,?_⟩
  · simp [score,totalRank]
  · exact tendsto_const_nhds.congr fun _ => (zero_price hp).symm
  · have h := operator_bound .total Nat.one_pos hp
    rw [total_error,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    exact tendsto_const_nhds.congr fun _ => le_antisymm (traceError_nonneg _ hp.proj) h

end BoundaryDomains.Bounds.Loss
