import Theoretical.Foundations.MagicSquare.MagicPacking

/-! # Six complete measurements on the same four-dimensional space -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem full_row (s : Fin 6) : ∑ v, rows s v = 1 := by
  rw [Fintype.sum_prod_type]
  change (∑ c : Context, ∑ a : Answer, if rowIndex c = s then joint c a else 0) = 1
  rw [sum_eq_single_of_mem (rowIndex.symm s) (mem_univ _)]
  · simp only [Equiv.apply_symm_apply,ite_true,joint_complete]
  · intro c _ hn
    have he : rowIndex c ≠ s := fun e => hn (rowIndex.eq_symm_apply.mpr e)
    simp [he]

theorem six_measurements (F : Coeff) : Flips.Measurements F graph rows := by
  constructor
  · intro s v
    unfold rows
    split
    · exact (table_fits F).proj _
    · exact ⟨by simp,by simp⟩
  · intro s v
    change Entries F (rows s v)
    unfold rows
    split
    · exact table_entries F _
    · exact Entries.zero _
  · exact full_row
  · intro s u v hn
    unfold rows
    split_ifs with hu hv
    · exact edge_zero ⟨hn,Or.inl (rowIndex.injective (hu.trans hv.symm))⟩
    all_goals simp
  · intro s t hst u v h
    unfold rows
    split_ifs with hu hv
    · rcases h with rfl|he
      · exact (hst (hu.symm.trans hv)).elim
      · exact edge_zero he
    all_goals simp

theorem quantum (F : Coeff) : Flips.quantumNumber F graph = 6 := by
  refine le_antisymm ?_ ((Flips.quantum_maximum F graph).2
    ⟨4,by decide,rows,six_measurements F⟩)
  obtain ⟨d,hd,P,hp⟩ := (Flips.quantum_maximum F graph).1
  simpa [Context] using Flips.size_bound hd (Flips.push_measurements forgetAnswers hp)

end BoundaryDomains.Magic
