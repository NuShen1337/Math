import Theoretical.Rank.RankTruncation
import Theoretical.Machines.BitOracle.BitBlockRows

namespace NPOracle.ScoreMachine

open BitEmit AdaptiveSATBlocks BatchAdvice

variable {p m : Nat}

private def selected (a : Transcript ((p+1)*(m+1))) : Fin (p+1) :=
  let f := fun i : Fin (p+1) => readTable a i (0 : Fin (m+1))
  ⟨countBits f - 1,by
    have h : countBits f ≤ p+1 := by
      rw [countBits,List.sum_ofFn]
      calc
        _ ≤ ∑ _i : Fin (p+1), (1 : Nat) := Finset.sum_le_sum fun i _ => by split <;> omega
        _ = _ := by simp
    omega⟩

/-- The first column marks feasible scores. The remaining columns carry
the output at each score, starting with score zero. -/
def readout (a : Transcript ((p+1)*(m+1))) : List Bool :=
  List.ofFn fun j : Fin m => readTable a (selected a) j.succ

theorem readout_eq {a : Transcript ((p+1)*(m+1))} {v : Nat} (hv : v ≤ p)
    (h : ∀ i : Fin (p+1), readTable a i (0 : Fin (m+1)) = true ↔ i.val ≤ v) :
    readout a = List.ofFn (fun j : Fin m =>
      readTable a ⟨v,Nat.lt_succ_of_le hv⟩ j.succ) := by
  have col : (fun i : Fin (p+1) => readTable a i (0 : Fin (m+1))) =
      RankTruncation.thresholds p (v+1) := by
    funext i
    exact Bool.eq_iff_iff.mpr ((h i).trans (by simp [RankTruncation.thresholds]))
  have eq : selected a = ⟨v,Nat.lt_succ_of_le hv⟩ := by
    apply Fin.ext
    simp only [selected,col,RankTruncation.count,min_eq_right (Nat.succ_le_succ hv)]
    rfl
  rw [readout,eq]

theorem readout_writer {X : Type} {s : X → List Bool} {p m : X → Nat}
    (hp : Counts s p) (hm : Counts s m)
    (a : ∀ x, Transcript ((p x+1)*(m x+1))) (ha : Writes s (fun x => List.ofFn (a x))) :
    Writes s (fun x => readout (a x)) := by
  let n := fun x => p x + 1
  have hn := hp.add (Counts.constant s 1)
  have width := hm.add (Counts.constant s 1)
  have rows := Writes.subrow (m := fun z : Rows n => n z.1) (width.row n)
    (bits := fun z => a z.1) (ha.row n) (fun z => z.2) (Counts.column s n)
  have col := Tests.digit (f := fun z : Rows n => readTable (a z.1) z.2)
    rows (fun _ => 0) (Counts.constant _ 0)
  have idx := (hn.bits (fun x i => readTable (a x) i (0 : Fin (m x+1))) col).sub
    (Counts.constant s 1)
  have row := Writes.subrow width (bits := a) ha (fun x => selected (a x)) idx
  refine (row.drop (Counts.constant s 1)).eq fun x => ?_
  rw [List.ofFn_succ]
  rfl

end NPOracle.ScoreMachine
