import Theoretical.Rank.KrentelClassModel
import Paper.EmptyBisectionMachine

namespace NPOracle.EmptyRaw

open NegativeRaw ThresholdEncoding EmptyIndependent

theorem value_rank (w : List Bool) :
    IsRank (empty (D0.width w)) (D0.eval w) (topSystem _) (value w) :=
  (EmptySearch.recover (F := topSystem _) (fun _ _ _ _ _ => trivial) (D0.eval w)).2

theorem exactBits_spec (w : List Bool) :
    (exactBits w).length = rounds w ∧ readNat (exactBits w) = value w := by
  have bound := EmptySearch.positive_bound (G := empty _) (fun _ _ => id) (value_rank w).1
  have fit : value w < 2 ^ rounds w := lt_of_le_of_lt bound Nat.lt_log2_self
  simp [exactBits,readNat_ofFn,binaryValue_encode,Nat.mod_eq_of_lt fit]

theorem exactBits_unique {w out : List Bool} (size : out.length = rounds w)
    (rank : IsRank (empty (D0.width w)) (D0.eval w) (topSystem _) (readNat out)) :
    out = exactBits w := by
  have eq := Nat.le_antisymm ((value_rank w).2 _ rank.1) (rank.2 _ (value_rank w).1)
  unfold exactBits
  rw [← eq,← size,readNat,encode_binaryValue]
  simp

theorem exactBits_iff (w out : List Bool) :
    out = exactBits w ↔ out.length = rounds w ∧
      IsRank (empty (D0.width w)) (D0.eval w) (topSystem _) (readNat out) := by
  constructor
  · rintro rfl
    exact ⟨(exactBits_spec w).1,(exactBits_spec w).2.symm ▸ value_rank w⟩
  · exact fun h => exactBits_unique h.1 h.2

theorem exactBits_mem : Krentel.InFPLogNP exactBits := by
  obtain ⟨M,time,run⟩ := exact_machine
  obtain ⟨p,bound⟩ := uniform0.width.bound
  refine ⟨language,language_np,M,time,p,fun w => ?_⟩
  obtain ⟨out,qs,tr,count,size,rank⟩ := run w
  refine ⟨qs,(exactBits_unique size rank) ▸ tr,?_⟩
  rw [count,rounds]
  apply Nat.add_le_add_right
  have le : D0.width w ≤ p.eval w.length := bound w
  by_cases z : D0.width w = 0
  · simp [z]
  exact (Nat.le_log2 (by omega : p.eval w.length ≠ 0)).mpr ((Nat.log2_self_le z).trans le)

end NPOracle.EmptyRaw
