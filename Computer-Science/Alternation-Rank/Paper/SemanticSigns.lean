import Paper.Transcript

namespace NPOracle

variable {n : Nat}

theorem semantic_signs_iff (G : SignedDAG n) (F : System n) :
    ContainsSemanticSigns G F ↔ Respects G F := by
  constructor
  · intro hs i p q hpq hp
    let mix (k : Nat) : History i := fun j => if j.val < k then q j else p j
    have hinitial : mix 0 = p := by funext j; simp [mix]
    have hfinal : mix i.val = q := by funext j; simp [mix, j.isLt]
    have hmix : ∀ k, k ≤ i.val → F i (mix k) := by
      intro k
      induction k with
      | zero => simpa only [hinitial] using fun _ : 0 ≤ i.val => hp
      | succ k ih =>
        intro hk
        let j : Fin i.val := ⟨k, by omega⟩
        have hf := ih (by omega)
        have hpos : mix (k + 1) j = q j := by simp [mix, j]
        have hprev : mix k j = p j := by simp [mix, j]
        have hsame : OneCoordinate (mix (k + 1)) (mix k) j := by
          intro l hl
          have hne : l.val ≠ k := by
            intro he
            exact hl (Fin.ext he)
          have he : (l.val < k + 1) ↔ l.val < k := by omega
          simp [mix, he]
        apply Classical.byContradiction
        intro hn
        have hs' := hs i _ _ j hsame hn hf
        cases hq : q j <;> cases hp' : p j
        · have he : mix (k + 1) = mix k := by
            funext l
            by_cases hl : l = j
            · subst l
              simp [hpos, hprev, hq, hp']
            · exact hsame l hl
          exact hn (he.symm ▸ hf)
        · have hpos' := hs'.1 (hpos.trans hq) (hprev.trans hp')
          exact Bool.noConfusion (hq.symm.trans ((hpq j).1 hpos' hp'))
        · have hneg' := hs'.2 (hpos.trans hq) (hprev.trans hp')
          exact Bool.noConfusion (hp'.symm.trans ((hpq j).2 hneg' hq))
        · have he : mix (k + 1) = mix k := by
            funext l
            by_cases hl : l = j
            · subst l
              simp [hpos, hprev, hq, hp']
            · exact hsame l hl
          exact hn (he.symm ▸ hf)
    rw [← hfinal]
    exact hmix _ (Nat.le_refl _)
  · intro hf i p q j hsame hp hq
    constructor
    · intro hpj hqj
      apply Classical.byContradiction
      intro hpos
      apply hp (hf i q p ?_ hq)
      intro l
      by_cases he : l = j
      · subst l
        exact ⟨fun h => False.elim (hpos h),
          fun _ ht => False.elim (Bool.noConfusion (hpj.symm.trans ht))⟩
      · rw [hsame l he]
        exact ⟨fun _ h => h, fun _ h => h⟩
    · intro hpj hqj
      apply Classical.byContradiction
      intro hneg
      apply hp (hf i q p ?_ hq)
      intro l
      by_cases he : l = j
      · subst l
        exact ⟨fun _ ht => False.elim (Bool.noConfusion (hqj.symm.trans ht)),
          fun h => False.elim (hneg h)⟩
      · rw [hsame l he]
        exact ⟨fun _ h => h, fun _ h => h⟩

end NPOracle
