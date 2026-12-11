import Theoretical.Machines.Circuits.BooleanCircuitModel

namespace NPOracle.BooleanCircuit

variable {n : Nat}

private theorem values_agree (C : BooleanCircuit n) (x : Transcript n) {k l : Nat}
    (hkl : k ≤ l) (hl : l ≤ C.gateCount) (i : Fin (n + k)) :
    C.values x l hl (i.castLE (Nat.add_le_add_left hkl n)) = C.values x k (hkl.trans hl) i := by
  induction l generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ l ih =>
    by_cases hk : k ≤ l
    · have hi : i.castLE (Nat.add_le_add_left hkl n) = (i.castLE (Nat.add_le_add_left hk n)).castSucc :=
        Fin.ext rfl
      rw [hi, values, Fin.snoc_castSucc]
      exact ih hk (Nat.le_of_succ_le hl) i
    · have he : k = l + 1 := by omega
      subst k
      rfl

theorem values_run (C : BooleanCircuit n) (x : Transcript n) :
    C.Runs x (C.values x C.gateCount (Nat.le_refl _)) := by
  constructor
  · intro i
    exact values_agree C x (Nat.zero_le _) (Nat.le_refl _) i
  · intro i
    let v := C.values x C.gateCount (Nat.le_refl _)
    let earlier := C.values x i.val i.isLt.le
    calc
      v (i.natAdd n) = C.values x (i.val + 1) i.isLt (Fin.last (n + i.val)) :=
        values_agree C x i.isLt (Nat.le_refl _) (Fin.last (n + i.val))
      _ = (C.gate i).eval earlier := by
        rw [values]
        exact Fin.snoc_last (α := fun _ => Bool) _ _
      _ = (C.gate i).eval (fun j => v ⟨j.val, by omega⟩) := by
        apply congrArg (C.gate i).eval
        funext j
        exact (values_agree C x i.isLt.le (Nat.le_refl _) j).symm

theorem runs_unique (C : BooleanCircuit n) (x : Transcript n) {a b : Transcript (n + C.gateCount)}
    (ha : C.Runs x a) (hb : C.Runs x b) : a = b := by
  have he (j : Nat) : ∀ hj : j < n + C.gateCount, a ⟨j, hj⟩ = b ⟨j, hj⟩ := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hn : j < n
      · exact (ha.1 ⟨j, hn⟩).trans (hb.1 ⟨j, hn⟩).symm
      · let gate : Fin C.gateCount := ⟨j - n, by omega⟩
        have hg : gate.natAdd n = ⟨j, hj⟩ := by
          apply Fin.ext
          change n + (j - n) = j
          omega
        rw [← hg, ha.2, hb.2]
        apply congrArg (C.gate gate).eval
        funext i
        exact ih i.val (by have hval := i.isLt; change i.val < n + (j - n) at hval; omega) _
  exact funext fun i => he i.val i.isLt

@[simp] theorem eval_ofFormula (p : UnboundedFormula (Fin n)) (x : Transcript n) :
    (ofFormula p).eval x = p.eval x := by
  unfold eval ofFormula
  rw [values]
  change Fin.snoc (α := fun _ => Bool) x (p.eval x) (Fin.last n) = p.eval x
  exact Fin.snoc_last (α := fun _ => Bool) _ _

@[simp] theorem eval_constant (x : Transcript n) (b : Bool) : (constant n b).eval x = b := by
  rw [constant, eval_ofFormula]
  rfl

@[simp] theorem eval_projection (i : Fin n) (x : Transcript n) : (projection i).eval x = x i := rfl

end NPOracle.BooleanCircuit
