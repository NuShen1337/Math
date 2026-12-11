import Paper.ComponentModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace NPOracle

theorem bitChange_triangle (a b c : Bool) :
    bitChange a c ≤ bitChange a b + bitChange b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem bitChange_le_one (a b : Bool) : bitChange a b ≤ 1 := by
  unfold bitChange
  split <;> omega

namespace ChangePath

variable {X Y : Type} {r : X → X → Prop} {f : X → Bool}

theorem push {x y : X} {k : Nat} (h : ChangePath r f x y k)
    (v : X → Y) (s : Y → Y → Prop) (g : Y → Bool)
    (hrel : ∀ a b, r a b → s (v a) (v b)) (hout : ∀ a, g (v a) = f a) :
    ChangePath s g (v x) (v y) k := by
  induction h with
  | nil => exact .nil _
  | @snoc b c l _ hstep ih =>
    have hh := ChangePath.snoc ih (hrel b c hstep)
    simpa only [hout] using hh

theorem append {x y z : X} {k l : Nat} (h : ChangePath r f x y k)
    (hg : ChangePath r f y z l) : ChangePath r f x z (k + l) := by
  induction hg with
  | nil => exact h
  | snoc _ hstep ih => rw [← Nat.add_assoc]; exact .snoc ih hstep

/-- Keep the first point and just the endpoints of actual output changes.
The retained chain ends below the original endpoint with the same output. -/
theorem alternating {x y : X} {k : Nat} (h : ChangePath r f x y k)
    (refl : ∀ a, r a a) (trans : ∀ a b c, r a b → r b c → r a c) :
    ∃ v : Fin (k + 1) → X, v 0 = x ∧
      (∀ i j, i ≤ j → r (v i) (v j)) ∧
      (∀ i : Fin k, f (v i.castSucc) ≠ f (v i.succ)) ∧
      r (v (Fin.last k)) y ∧ f (v (Fin.last k)) = f y := by
  induction h with
  | nil =>
    refine ⟨fun _ => x, rfl, fun _ _ _ => refl _, ?_, refl _, rfl⟩
    intro i
    exact i.elim0
  | @snoc b c l _ hbc ih =>
    obtain ⟨v, hv, hmono, hflip, hend, hsame⟩ := ih
    by_cases h : f b = f c
    · rw [bitChange, ite_eq_left h]
      exact ⟨v, hv, hmono, hflip, trans _ _ _ hend hbc, hsame.trans h⟩
    · rw [bitChange, ite_eq_right h]
      let w : Fin (l + 2) → X := Fin.lastCases c v
      have w_old (i : Fin (l + 1)) : w i.castSucc = v i := Fin.lastCases_castSucc i
      have w_new : w (Fin.last (l + 1)) = c := Fin.lastCases_last
      refine ⟨w, (w_old 0).trans hv, ?_, ?_, by rw [w_new]; apply refl, by rw [w_new]⟩
      · intro i j hij
        induction j using Fin.lastCases with
        | last =>
          rw [w_new]
          induction i using Fin.lastCases with
          | last => rw [w_new]; apply refl
          | cast i =>
            rw [w_old]
            exact trans _ _ _ (hmono _ _ (Fin.le_last i)) (trans _ _ _ hend hbc)
        | cast j =>
          rw [w_old]
          induction i using Fin.lastCases with
          | last => exact ((not_le_of_gt (Fin.castSucc_lt_last j)) hij).elim
          | cast i => rw [w_old]; exact hmono _ _ hij
      · intro i
        induction i using Fin.lastCases with
        | last =>
          change f (w (Fin.last l).castSucc) ≠ f (w (Fin.last (l + 1)))
          rw [w_old, w_new, hsame]
          exact h
        | cast i =>
          change f (w i.castSucc.castSucc) ≠ f (w i.succ.castSucc)
          rw [w_old, w_old]
          exact hflip i

end ChangePath

namespace ComponentGrid

variable {I : Type} [Fintype I] [DecidableEq I]

def lower (c : Point I) (i : I) : Point I :=
  Function.update c i (c i - 1)

private def mass (c : Point I) : Nat := ∑ i, c i

private theorem lower_lt_mass (c : Point I) {i : I} (hi : 0 < c i) :
    mass (lower c i) < mass c := by
  unfold mass
  apply Finset.sum_lt_sum
  · intro j _
    by_cases he : j = i
    · subst j
      simp [lower]
    · simp [lower, he]
  · exact ⟨i, Finset.mem_univ _, by simp [lower]; omega⟩

/-- The predecessor recurrence of A6, with the empty maximum set to zero. -/
def gridValue (g : (I → Bool) → Bool) (c : Point I) : Nat :=
    Finset.univ.sup fun i => if _hi : 0 < c i then
    gridValue g (lower c i) + bitChange (parity g (lower c i)) (parity g c)
  else 0
termination_by mass c
decreasing_by exact lower_lt_mass c _hi

@[simp] theorem grid_value_zero (g : (I → Bool) → Bool) : gridValue g (fun _ => 0) = 0 := by
  rw [gridValue]
  simp

omit [Fintype I] in
theorem advance_mono {c d : Point I} (h : Advance c d) : c ≤ d := by
  obtain ⟨i, rfl⟩ := h
  intro j
  by_cases he : j = i
  · subst j
    simp
  · simp [he]

omit [Fintype I] in
private theorem lower_advance (c : Point I) (i : I) (hi : 0 < c i) : Advance (lower c i) c := by
  refine ⟨i, ?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simp [lower]
    omega
  · simp [lower, h]

theorem grid_advance (g : (I → Bool) → Bool) {c d : Point I} (h : Advance c d) :
    gridValue g c + bitChange (parity g c) (parity g d) ≤ gridValue g d := by
  obtain ⟨i, rfl⟩ := h
  let d := Function.update c i (c i + 1)
  have hi : 0 < d i := by simp [d]
  have hl : lower d i = c := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [lower, d]
    · simp [lower, d, hj]
  change gridValue g c + bitChange (parity g c) (parity g d) ≤ gridValue g d
  conv_rhs => rw [gridValue]
  apply Finset.le_sup_of_le (Finset.mem_univ i)
  rw [dite_eq_left hi, hl]

/-- Refining a simultaneous increase into unit coordinate steps can preserve
at least the change between its endpoints. -/
theorem grid_jump (g : (I → Bool) → Bool) (c d : Point I) (hle : c ≤ d) :
    gridValue g c + bitChange (parity g c) (parity g d) ≤ gridValue g d := by
  by_cases he : c = d
  · subst d
    simp [bitChange]
  · have hex : ∃ i, c i < d i := by
      by_contra! hn
      exact he (funext fun i => Nat.le_antisymm (hle i) (hn i))
    obtain ⟨i, hi⟩ := hex
    let e := lower d i
    have hce : c ≤ e := by
      intro j
      by_cases hj : j = i
      · subst j
        simp [e, lower]
        omega
      · simpa [e, lower, hj] using hle j
    have hcd := grid_jump g c e hce
    have hed : gridValue g e + bitChange (parity g e) (parity g d) ≤ gridValue g d :=
      grid_advance g (lower_advance d i (by omega))
    have ht := bitChange_triangle (parity g c) (parity g e) (parity g d)
    omega
termination_by mass d
decreasing_by exact lower_lt_mass d (by omega)

theorem grid_path_le (g : (I → Bool) → Bool) {c d : Point I} {k : Nat}
    (h : ChangePath Advance (parity g) c d k) : gridValue g c + k ≤ gridValue g d := by
  induction h with
  | nil => simp
  | snoc _ hstep ih =>
    have hh := grid_advance g hstep
    omega

theorem grid_attained (g : (I → Bool) → Bool) (c : Point I) :
    ChangePath Advance (parity g) (fun _ => 0) c (gridValue g c) := by
  by_cases he : c = fun _ => 0
  · subst c
    rw [grid_value_zero]
    exact .nil _
  · let option (i : I) := if 0 < c i then
      gridValue g (lower c i) + bitChange (parity g (lower c i)) (parity g c) else 0
    have hval : gridValue g c = Finset.univ.sup option := by
      rw [gridValue]
      rfl
    have hex : ∃ i, 0 < c i := by
      by_contra! hn
      exact he (funext fun i => Nat.eq_zero_of_le_zero (hn i))
    have hmax : ∃ i, 0 < c i ∧ option i = gridValue g c := by
      by_cases hz : gridValue g c = 0
      · obtain ⟨i, hi⟩ := hex
        refine ⟨i, hi, Nat.le_antisymm ?_ (by omega)⟩
        exact hval ▸ Finset.le_sup (f := option) (Finset.mem_univ i)
      · have hne : (Finset.univ : Finset I).Nonempty := by
          obtain ⟨i, _⟩ := hex
          exact ⟨i, Finset.mem_univ i⟩
        obtain ⟨i, _, hi⟩ := Finset.sup_mem_of_nonempty (f := option) hne
        have hopt : option i = gridValue g c := hi.trans hval.symm
        have hp : 0 < c i := by
          by_contra hn
          exact hz (hopt.symm.trans (ite_eq_right hn))
        exact ⟨i, hp, hopt⟩
    obtain ⟨i, hi, hm⟩ := hmax
    have hp := grid_attained g (lower c i)
    have hstep := ChangePath.snoc hp (lower_advance c i hi)
    change (if 0 < c i then _ else 0) = _ at hm
    rw [ite_eq_left hi] at hm
    exact hm ▸ hstep
termination_by mass c
decreasing_by exact lower_lt_mass c hi

theorem is_grid_value (g : (I → Bool) → Bool) (c : Point I) :
    IsGridValue g c (gridValue g c) :=
  ⟨grid_attained g c, fun _ h => by simpa using grid_path_le g h⟩

theorem grid_recurrence_exists (g : (I → Bool) → Bool) :
    ∃ value : Point I → Nat, value (fun _ => 0) = 0 ∧
      (∀ c, value c = Finset.univ.sup fun i => if 0 < c i then
        let p := Function.update c i (c i - 1)
        value p + bitChange (parity g p) (parity g c)
        else 0) ∧
      ∀ c, IsGridValue g c (value c) := by
  refine ⟨gridValue g, grid_value_zero g, ?_, is_grid_value g⟩
  intro c
  conv_lhs => rw [gridValue]
  simp only [lower, dite_eq_ite]

theorem grid_state_count (cap : Point I) :
    Fintype.card (∀ i, Fin (cap i + 1)) = ∏ i, (cap i + 1) := by
  simp [Fintype.card_pi]

end ComponentGrid

end NPOracle
