import Theoretical.Foundations.Chains.PairList
import Theoretical.Foundations.Chains.BlocksOrder

/-! # Ordering an independent family by its opening records -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {R : Signs ι} {g : Word ι → Bool}

theorem order_independent {s : Finset (Flip R g)} (h : (conflict R g).IsIndepSet s) :
    ∃ L : List (Flip R g), L.length = s.card ∧ L.Pairwise Before := by
  let r (A B : Flip R g) := toLex A.val.1 ≤ toLex B.val.1
  have : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  let L := List.insertionSort r s.toList
  have hp : L.Perm s.toList := List.perm_insertionSort _ _
  have hn := List.nodup_iff_pairwise_ne.mp (hp.nodup_iff.mpr s.nodup_toList)
  refine ⟨L,hp.length_eq.trans (Finset.length_toList _),?_⟩
  have ht : L.Pairwise r := List.pairwise_insertionSort _ _
  refine (ht.and hn).imp_of_mem ?_
  intro A B ha hb he
  by_contra hc
  have hf : ¬ Before B A := fun e => (before_order e).not_ge he.1
  exact h (mem_toList.mp (hp.mem_iff.mp ha)) (mem_toList.mp (hp.mem_iff.mp hb))
    he.2 ⟨he.2,hc,hf⟩

theorem maximum_chain (R : Signs ι) (g : Word ι → Bool) :
    2*(conflict R g).indepNum + delta g ∈ counts R g := by
  obtain ⟨s,hs⟩ := (conflict R g).exists_isNIndepSet_indepNum
  obtain ⟨L,hl,ho⟩ := order_independent hs.1
  refine ⟨unpack L,(realizable_iff _ _).mpr (unpack_chain ho),?_⟩
  rw [unpack_count,hl,hs.2]

end BoundaryDomains.Flips
