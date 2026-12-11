import Paper.Alternation
import Theoretical.Semantic.Completion

namespace NPOracle

variable {n : Nat}

theorem adverse_parent {G : SignedDAG n} {F H : System n} (hle : Below F H)
    (hH : Respects G H) {x y : Transcript n} (hx : Runs F x) (hy : Runs H y)
    (i : Fin n) (hxi : x i = true) (hyi : y i = false) :
    BlocksComparison G i (history x i) (history y i) := by
  apply blocks_iff_not_le.mpr
  intro hp
  have ht := (hy i).mpr (hH i _ _ hp (hle i _ ((hx i).mp hxi)))
  exact Bool.noConfusion (hyi.symm.trans ht)

theorem complete_negative_compatible (x y : Transcript n) :
    Compatible (CompleteNegative n) x y ↔ binaryValue x ≤ binaryValue y := by
  constructor
  · intro h
    by_cases he : x = y
    · simp [he]
    · exact Nat.le_of_lt (compatible_binary_lt h he)
  · intro h i hxi hp
    by_cases he : x = y
    · simpa [he] using hxi
    obtain ⟨j, hdiff, hpre⟩ := first_disagreement he
    have hxj : x j = false := by
      cases ht : x j
      · rfl
      · cases hyj : y j
        · have hn := binary_rises hyj ht hpre.symm
          omega
        · exact False.elim (hdiff (ht.trans hyj.symm))
    have hyj : y j = true := by
      cases ht : y j
      · exact False.elim (hdiff (hxj.trans ht.symm))
      · rfl
    by_cases hij : i.val < j.val
    · exact (earlier_agree hpre i hij).symm.trans hxi
    · by_cases hie : i = j
      · simpa [hie] using hyj
      · have hji : j.val < i.val := by omega
        have ht := (hp ⟨j.val, hji⟩).2 trivial hyj
        exact False.elim (Bool.noConfusion (hxj.symm.trans ht))

end NPOracle
