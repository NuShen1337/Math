import Theoretical.Witness.WitnessBreakpointIntervals
import Theoretical.Machines.Core.FiniteSums

namespace NPOracle.WitnessBreakpoint.Rotation

variable (r : Rotation)

theorem count_le : r.count ≤ r.a := by
  have hm := r.offset
  have ha := r.period
  have hd := r.span
  unfold count lo hi mid
  omega

theorem count_eq :
    r.count = wordChanges (fun i : Fin (r.a+1) => r.prediction i.val) := by
  classical
  let changes := Finset.univ.filter fun i : Fin r.a =>
    r.prediction i.val ≠ r.prediction (i.val+1)
  have eq : wordChanges (fun i : Fin (r.a+1) => r.prediction i.val) = changes.card := by
    rw [wordChanges,total_eq_sum,Finset.card_eq_sum_ones]
    unfold changes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [indicator]
  rw [eq]
  have ok (j : Fin r.count) : r.changeAt (r.pick j.val) :=
    (r.pick_iff _).mpr ⟨j.val,j.isLt,rfl⟩
  let f (j : Fin r.count) : Fin r.a :=
    ⟨r.pick j.val - 1,by have := (ok j).1; have := (ok j).2.1; omega⟩
  have mem (i : Fin r.a) : i ∈ changes ↔ r.changeAt (i.val+1) := by
    simp [changes,changeAt]
    exact fun _ => i.isLt
  have fe (j : Fin r.count) : (f j).val+1 = r.pick j.val := Nat.sub_add_cancel (ok j).1
  let g (j : Fin r.count) : ↥changes := ⟨f j,(mem _).mpr (by rw [fe]; exact ok j)⟩
  have inj : Function.Injective g := by
    intro i j h
    have e : f i = f j := congrArg Subtype.val h
    have ep : r.pick i.val = r.pick j.val := by rw [← fe,← fe,e]
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact ((r.pick_strict lt).ne ep).elim
    · exact eq
    · exact ((r.pick_strict gt).ne ep.symm).elim
  have sur : Function.Surjective g := by
    intro i
    obtain ⟨j,hj,e⟩ := (r.pick_iff _).mp ((mem _).mp i.property)
    refine ⟨⟨j,hj⟩,Subtype.ext (Fin.ext ?_)⟩
    change r.pick j - 1 = _
    omega
  simpa using Fintype.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)

end NPOracle.WitnessBreakpoint.Rotation
