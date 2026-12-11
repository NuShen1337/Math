import Theoretical.Witness.WitnessBreakpointIntervalsModel

namespace NPOracle.WitnessBreakpoint.Rotation

variable (r : Rotation)

private theorem mask_step (i : Nat) (pos : 1 ≤ i) :
    r.mask (i-1) = r.mask i ↔ r.d ≤ (i+r.u) % r.m := by
  have hm := r.offset
  have hd := r.span
  have he := r.even
  let t := (i-1+r.u) % r.m
  have ht : t < r.m := Nat.mod_lt _ (by omega)
  have step : (i+r.u) % r.m = if t+1 = r.m then 0 else t+1 := by
    rw [show i+r.u = (i-1+r.u)+1 by omega,← Nat.mod_add_mod]
    change (t+1) % r.m = _
    split
    next e => rw [e,Nat.mod_self]
    next h => exact Nat.mod_eq_of_lt (by omega)
  unfold mask
  dsimp only
  rw [step]
  change decide (t < r.d ∧ t % 2 = 0) = _ ↔ _
  rw [decide_eq_decide]
  split <;> omega

theorem intervals (i : Nat) :
    r.changeAt i ↔ (r.lo ≤ i ∧ i < r.mid) ∨ (r.hi ≤ i ∧ i < r.a+1) := by
  have hm := r.offset
  have ha := r.period
  have hd := r.span
  unfold changeAt lo hi mid
  by_cases h : 1 ≤ i ∧ i ≤ r.a
  · have eq : r.prediction (i-1) ≠ r.prediction i ↔ r.mask (i-1) = r.mask i := by
      have parity : ((i-1)%2 == 1) = !(i%2 == 1) := by
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      unfold prediction
      rw [parity]
      cases i%2 == 1 <;> cases r.mask (i-1) <;> cases r.mask i <;> decide
    rw [eq,r.mask_step i h.1]
    by_cases lt : i+r.u < r.m
    · rw [Nat.mod_eq_of_lt lt]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  · omega

theorem pick_iff (i : Nat) :
    r.changeAt i ↔ ∃ j, j < r.count ∧ r.pick j = i := by
  rw [intervals]
  have hm := r.offset
  have ha := r.period
  have hd := r.span
  have l : r.lo ≤ r.mid := by unfold lo mid; omega
  have m : r.mid ≤ r.hi := by unfold hi mid; omega
  have t : r.hi ≤ r.a+1 := by unfold hi; omega
  unfold count pick
  constructor
  · rintro (h|h)
    · exact ⟨i-r.lo,by omega,by split <;> omega⟩
    · exact ⟨(r.mid-r.lo)+(i-r.hi),by omega,by split <;> omega⟩
  · rintro ⟨j,h,rfl⟩
    split <;> omega

theorem pick_strict {i j : Nat} (lt : i < j) : r.pick i < r.pick j := by
  have ha := r.period
  have m : r.mid ≤ r.hi := by unfold hi mid; omega
  unfold pick
  split <;> split <;> omega

theorem initial : r.prediction 0 = decide (r.u < r.d ∧ r.u % 2 = 0) := by
  simp [prediction,mask,Nat.mod_eq_of_lt r.offset]

end NPOracle.WitnessBreakpoint.Rotation
