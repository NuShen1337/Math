import Paper.ActivationChoiceModel
import Paper.ActivationValue

namespace NPOracle.ActivationChoice

variable {n : Nat}

theorem scan_spec (x : Transcript n) (score : Fin n → Nat) (is : List (Fin n)) :
    Optimal x score is (scan x score is) := by
  induction is with
  | nil => simp [Optimal, scan]
  | cons i is ih =>
    obtain ⟨hv, hu, hs, hn⟩ := ih
    rw [scan]
    split
    next h =>
      refine ⟨congrArg Nat.succ hv, ?_, ?_, by simp⟩
      · intro j hj hjx
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.le_refl _
        · exact Nat.le_trans (hu j hj hjx) h.2
      · intro j hj
        cases Option.some.inj hj
        exact ⟨List.mem_cons_self, h.1, rfl⟩
    next h =>
      refine ⟨congrArg Nat.succ hv, ?_, ?_, ?_⟩
      · intro j hj hjx
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.le_of_lt (Nat.lt_of_not_le fun hl => h ⟨hjx, hl⟩)
        · exact hu j hj hjx
      · intro j hj
        obtain ⟨hm, he⟩ := hs j hj
        exact ⟨List.mem_cons_of_mem _ hm, he⟩
      · intro he
        obtain ⟨hz, ha⟩ := hn he
        refine ⟨hz, ?_⟩
        intro j hj hjx
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h ⟨hjx, hz ▸ Nat.zero_le _⟩
        · exact ha j hj hjx

theorem choose_spec (x : Transcript n) (score : Fin n → Nat) :
    let r := scan x score (List.finRange n)
    r.visits = n ∧ (r.index = none ↔ ∀ i, x i ≠ false) ∧
    (∀ i, r.index = some i → x i = false ∧ r.value = score i ∧
      ∀ j, x j = false → score j ≤ score i) := by
  obtain ⟨hv, hu, hs, hn⟩ := scan_spec x score (List.finRange n)
  refine ⟨by simpa using hv, ⟨fun he i => (hn he).2 i (List.mem_finRange i), ?_⟩, ?_⟩
  · intro h
    cases he : (scan x score (List.finRange n)).index with
    | none => rfl
    | some i => exact (h i (hs i he).2.1).elim
  · intro i hi
    obtain ⟨_, hx, he⟩ := hs i hi
    exact ⟨hx, he, fun j hj => Nat.le_trans (hu j (List.mem_finRange j) hj) (Nat.le_of_eq he)⟩

theorem scan_value (G : SignedDAG n) (g : Transcript n → Bool)
    (V : System n → Nat) (F : System n) :
    (scan (run F) (candidate G g V F) (List.finRange n)).value =
      (activationOptions G g V F).max?.getD 0 := by
  let r := scan (run F) (candidate G g V F) (List.finRange n)
  obtain ⟨_, hu, hs, hn⟩ := scan_spec (run F) (candidate G g V F) (List.finRange n)
  apply Nat.le_antisymm
  · cases he : r.index with
    | none => exact Nat.le_trans (Nat.le_of_eq (hn he).1) (Nat.zero_le _)
    | some i =>
      obtain ⟨hm, hx, hv⟩ := hs i he
      rw [hv]
      apply List.le_max?_getD_of_mem
      exact List.mem_map.mpr ⟨i, hm, ite_eq_left hx⟩
  · cases he : (activationOptions G g V F).max? with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨i, hm, rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp he).1
      dsimp only [Option.getD]
      split
      next hi => exact hu i hm hi
      next => exact Nat.zero_le _

theorem scan_activationValue (G : SignedDAG n) (g : Transcript n → Bool) (F : System n) :
    (scan (run F) (candidate G g (activationValue G g) F) (List.finRange n)).value =
      activationValue G g F :=
  (scan_value G g _ F).trans (activationValue_rec F).symm

end NPOracle.ActivationChoice
