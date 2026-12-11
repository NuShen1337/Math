import Theoretical.Witness.HiddenLayerDiagonal
import Theoretical.Witness.OrderedLayerModel

namespace NPOracle

namespace OracleDiagonal

theorem rankSearch_trace (lo q : Nat) (answer : Nat → Bool) :
    ((rankSearch lo q).trace answer).length = q ∧
      ∀ cut ∈ (rankSearch lo q).trace answer, lo < cut ∧ cut < lo + 2 ^ q := by
  induction q generalizing lo with
  | zero => simp [rankSearch, OracleDecision.trace]
  | succ q ih =>
    let mid := lo + 2 ^ q
    let start := if answer mid then mid else lo
    have hp := Nat.two_pow_pos q
    have hright : lo + 2 ^ (q + 1) = mid + 2 ^ q := by
      dsimp [mid]
      rw [pow_succ]
      omega
    change (mid :: (rankSearch start q).trace answer).length = q + 1 ∧
      ∀ cut ∈ mid :: (rankSearch start q).trace answer, lo < cut ∧ cut < lo + 2 ^ (q + 1)
    exact ⟨by simp [(ih start).1], fun cut hcut => by
      rcases List.mem_cons.mp hcut with he | he
      · subst cut
        dsimp [mid] at *
        omega
      · obtain ⟨hlo, hhi⟩ := (ih start).2 cut he
        dsimp [start, mid] at *
        by_cases ha : answer (lo + 2 ^ q) = true
        · simp only [ha, ite_true] at hlo hhi
          omega
        · simp only [ha, Bool.false_eq_true, ite_false] at hlo hhi
          omega⟩

theorem rankSearch_ordered (lo q j : Nat) (hlo : lo ≤ j) (hhi : j < lo + 2 ^ q) :
    (rankSearch lo q).eval (fun cut => decide (cut ≤ j)) = j := by
  induction q generalizing lo with
  | zero => simp [rankSearch, OracleDecision.eval]; omega
  | succ q ih =>
    change (rankSearch (if decide (lo + 2 ^ q ≤ j) then lo + 2 ^ q else lo) q).eval _ = j
    by_cases h : lo + 2 ^ q ≤ j
    · simp only [decide_eq_true h, ite_true]
      apply ih _ h
      rw [pow_succ] at hhi
      omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]
      exact ih lo hlo (Nat.lt_of_not_ge h)

theorem layerThreshold_local (q cut : Nat) : LengthLocal (6 * q + 1) (layerThreshold q cut) := by
  intro left right he
  apply decide_eq_decide.mpr
  have h j : left (address q (binaryTranscript q (cut - 1)) (binaryTranscript (4 * q) j)) =
      right (address q (binaryTranscript q (cut - 1)) (binaryTranscript (4 * q) j)) :=
    he _ (address_length _ _ _).le
  simp only [h]

theorem layerThresholdQuery_correct (q cut : Nat) (O : Oracle) :
    (layerThresholdQuery q cut).answer O = layerThreshold q cut O := by
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨br, (⟨hz, rfl⟩ | ⟨hcut, j, rfl⟩), h⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hcut, j, h _ List.mem_cons_self⟩
  · rintro (hz | ⟨hcut, j, h⟩)
    · exact ⟨[], Or.inl ⟨hz, rfl⟩, fun _ ht => (List.not_mem_nil ht).elim⟩
    · refine ⟨_, Or.inr ⟨hcut, j, rfl⟩, fun test ht => ?_⟩
      rcases List.mem_singleton.mp ht with rfl
      exact h

theorem layerThreshold_installed (q cut : Nat) (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1))
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    layerThreshold q cut (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
      decide (cut ≤ i.val) := by
  apply decide_eq_decide.mpr
  have hi := i.isLt.trans_le (Nat.le_of_eq (Nat.sub_add_cancel (Nat.two_pow_pos q)))
  by_cases hq : cut = 0
  · simp [hq]
  by_cases hcut : cut < 2 ^ q
  · let idx : Fin (2 ^ q - 1) := ⟨cut - 1, by omega⟩
    have hmem (j : Fin (2 ^ (4 * q))) :=
      witnessPayload_answer q (Nat.sub_le _ _) (le_refl _) (OrderedWitness.active i) z bg idx j
    change (cut = 0 ∨ cut < 2 ^ q ∧ ∃ j : Fin (2 ^ (4 * q)),
      install q bg (witnessPayload q (OrderedWitness.active i) z)
        (address q (binaryTranscript q idx.val) (binaryTranscript (4 * q) j.val)) = true) ↔ _
    simp only [hq, false_or, hcut, true_and, hmem, Marked]
    constructor
    · rintro ⟨_, ha, _⟩
      change cut - 1 < i.val at ha
      omega
    · intro ha
      exact ⟨z idx, by change cut - 1 < i.val; omega, rfl⟩
  · simp [hq, hcut, show ¬ cut ≤ i.val by omega]

theorem orderedLayerLabel_installed (q : Nat) (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1))
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    orderedLayerLabel q (install q bg (witnessPayload q (OrderedWitness.active i) z)) = parityLabel i := by
  have hi := i.isLt.trans_le (Nat.le_of_eq (Nat.sub_add_cancel (Nat.two_pow_pos q)))
  simp only [orderedLayerLabel, layerThreshold_installed, rankSearch_ordered 0 q i.val
    (Nat.zero_le _) (by simpa using hi), parityLabel]

theorem orderedLayerLabel_local (q : Nat) : LengthLocal (6 * q + 1) (orderedLayerLabel q) := by
  intro left right he
  have h : (fun cut => layerThreshold q cut left) = fun cut => layerThreshold q cut right :=
    funext fun cut => layerThreshold_local q cut left right he
  dsimp only [orderedLayerLabel]
  rw [h]

end OracleDiagonal

end NPOracle
