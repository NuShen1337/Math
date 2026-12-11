import Paper.Transcript

namespace NPOracle

variable {n : Nat} {G : SignedDAG n} {F : System n}

theorem derived_snoc {i j k : Fin n} (h : Derived G i j)
    (hjk : j.val < k.val) (hp : G.pos k ⟨j.val, hjk⟩) : Derived G i k := by
  obtain ⟨l, hil, hn, hpath⟩ := h
  exact ⟨l, hil, hn, .snoc hjk hpath hp⟩

/-- Every spurious YES has an omitted YES among its derived predecessors. -/
theorem error_propagation (hF : Respects G F) {a b : Transcript n}
    (ha : Runs F a) (hb : Certified F b) (j : Fin n)
    (haj : a j = false) (hbj : b j = true) :
    ∃ i, a i = true ∧ b i = false ∧ Derived G i j := by
  classical
  have hn : ¬ LocalLE G j (history b j) (history a j) := by
    intro h
    have hyes := (ha j).mpr (hF j _ _ h (hb j j.isLt hbj))
    simp [haj] at hyes
  apply Classical.byContradiction
  intro noRoot
  apply hn
  intro k
  let i : Fin n := ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩
  constructor
  · intro hp (hib : b i = true)
    change a i = true
    cases hai : a i
    · obtain ⟨l, hal, hbl, hl⟩ := error_propagation hF ha hb i hai hib
      exact False.elim (noRoot ⟨l, hal, hbl, derived_snoc hl k.isLt hp⟩)
    · rfl
  · intro hm (hia : a i = true)
    change b i = true
    cases hib : b i
    · exact False.elim (noRoot ⟨i, hia, hib, ⟨j, k.isLt, hm, .nil j⟩⟩)
    · rfl
termination_by j.val

end NPOracle
