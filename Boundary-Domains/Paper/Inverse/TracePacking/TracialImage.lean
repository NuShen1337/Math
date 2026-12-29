import Paper.Inverse.TracePacking.TraceVanishing

/-! # A table in the quotient attaining at least the limiting graph value -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Tracial Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {E : V → V → Prop} {w : Ultrafilter ℕ}

theorem packed_witness [Fintype V] (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (E : V → V → Prop) :
    ∃ X : V → Tracial.Product w, Packed E X ∧ soft .complex E ≤ ∑ v, (tau w (X v)).re := by
  obtain ⟨u,A,hu,ha,he⟩ := slowly_maximizing E
  let P : V → SeqMat := fun i => ⟨fun n => A n i,1,fun n => ((ha n).proj i).norm_le_one⟩
  have hp (i : V) (n : ℕ) : IsProjection ((P i).val n) := (ha n).proj i
  refine ⟨fun i => quotient w (P i),⟨?_,?_⟩,?_⟩
  · intro i
    exact isStarProjection_iff'.mpr (projection_image w (hp i)).symm
  · intro i j hij
    rw [← map_mul,quotient_zero]
    exact (vanishing_pair hu ha hij).mono_left hw
  · have ht := (hu.mono_left hw).const_sub (soft .complex E)
    rw [sub_zero] at ht
    exact le_of_tendsto_of_tendsto ht (score_limit w P hp) (he.filter_mono hw)

end BoundaryDomains.Free
