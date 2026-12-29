import Theoretical.Foundations.Chains.Changes

/-! # From ordered flip blocks to all intermediate comparisons -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*} [LinearOrder ι] {R : Signs ι} {g : Word ι → Bool}

theorem unpack_mem {L : List (Flip R g)} {x : Word ι} (h : x ∈ unpack L) :
    ∃ B ∈ L, x = B.val.1 ∨ x = B.val.2 := by
  simpa [unpack] using h

theorem unpack_chain {L : List (Flip R g)} (hl : L.Pairwise Before) :
    (unpack L).Pairwise (Compatible R) := by
  induction L with
  | nil => simp [unpack]
  | cons A L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hl
    change (A.val.1 :: A.val.2 :: unpack L).Pairwise _
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,ih hb⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact A.property.2.1
      obtain ⟨B,hB,rfl|rfl⟩ := unpack_mem h
      · exact (ha B hB).2.1
      · exact (ha B hB).2.2.1
    · intro x hx
      obtain ⟨B,hB,rfl|rfl⟩ := unpack_mem hx
      · exact (ha B hB).2.2.2.1
      · exact (ha B hB).2.2.2.2

theorem unpack_count (L : List (Flip R g)) :
    changes g (g (fun _ => false)) (unpack L ++ [fun _ => true]) = 2*L.length + delta g := by
  induction L with
  | nil => simp [changes,unpack,delta,eq_comm]
  | cons A L ih =>
    change changes g _ (A.val.1 :: A.val.2 :: (unpack L ++ [fun _ => true])) = _
    have ht : g A.val.2 ≠ g A.val.1 := fun h => A.property.2.2.1 (h.symm.trans A.property.2.2.2)
    rw [changes,changes,ite_eq_right A.property.2.2.1,ite_eq_right ht,A.property.2.2.2,ih]
    simp only [List.length_cons]
    omega

end BoundaryDomains.Flips
