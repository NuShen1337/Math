import Theoretical.Rank.RankSignModel
import Theoretical.Rank.ActualRankEncoding
import Paper.SemanticSigns

namespace NPOracle.RankSign

theorem allowed_true (positive negative low high : Bool) :
    allowed positive negative low high = true ↔
      (low = false → high = true → positive = true) ∧
      (low = true → high = false → negative = true) := by
  cases positive <;> cases negative <;> cases low <;> cases high <;> decide

private theorem replaces_same {n : Nat} (x : Transcript n) (j : Fin n) :
    ∀ t, t ≠ j → replace x j false t = replace x j true t := by
  intro t ht
  simp [replace, Function.update_of_ne ht]

private theorem reconstruct {n : Nat} {x y : Transcript n} {j : Fin n} {bit : Bool}
    (same : ∀ t, t ≠ j → x t = y t) (hy : y j = bit) :
    replace x j bit = y := by
  funext t
  by_cases h : t = j
  · subst t; simpa [replace] using hy.symm
  · simpa [replace, Function.update_of_ne h] using same t h

theorem coordinateTests_iff (I : ActualRankEncoding.Instance) :
    (∀ i j x, coordinateTest (I.localCircuit i) j (I.signs.positive i j) (I.signs.negative i j) x = true) ↔
      ContainsSemanticSigns I.signs.graph I.system := by
  constructor
  · intro hall i p q j same hno hyes
    have no : (I.localCircuit i).eval p = false := by
      cases h : (I.localCircuit i).eval p with
      | false => rfl
      | true => exact False.elim (hno h)
    have yes : (I.localCircuit i).eval q = true := hyes
    have test := (allowed_true _ _ _ _).mp (hall i j p)
    constructor
    · intro h₀ h₁
      have e₀ := reconstruct (x := p) (fun _ _ => rfl) h₀
      have e₁ := reconstruct same h₁
      rw [e₀, e₁] at test
      exact test.1 no yes
    · intro h₁ h₀
      have e₀ := reconstruct same h₀
      have e₁ := reconstruct (x := p) (fun _ _ => rfl) h₁
      rw [e₀, e₁] at test
      exact test.2 yes no
  · intro hs i j x
    apply (allowed_true _ _ _ _).mpr
    constructor
    · intro hlo hhi
      have h := hs i (replace x j false) (replace x j true) j (replaces_same x j)
        (by change (I.localCircuit i).eval (replace x j false) ≠ true; simp [hlo]) hhi
      exact h.1 (by simp [replace]) (by simp [replace])
    · intro hlo hhi
      have h := hs i (replace x j true) (replace x j false) j (fun t ht => (replaces_same x j t ht).symm)
        (by change (I.localCircuit i).eval (replace x j true) ≠ true; simp [hhi]) hlo
      exact h.2 (by simp [replace]) (by simp [replace])

/-- Testing single-coordinate changes gives the existing all-pairs
decider, including systems with both signs at a coordinate. -/
theorem allCoordinates_eq (I : ActualRankEncoding.Instance) : allCoordinates I = ActualRankEncoding.respectsBit I := by
  apply Bool.eq_iff_iff.mpr
  rw [ActualRankEncoding.respectsBit_correct, ← semantic_signs_iff, ← coordinateTests_iff]
  simp only [allCoordinates, scanCoordinate, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i j x
    simpa only [encode_binaryValue] using h i j ⟨binaryValue x, binary_bound x⟩
  · intro h i j a
    exact h i j _

theorem scanCoordinate_true {n : Nat} (C : BooleanCircuit n) (j : Fin n) (positive negative : Bool) :
    scanCoordinate C j positive negative = true ↔ ∀ x, coordinateTest C j positive negative x = true := by
  simp only [scanCoordinate, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h x
    simpa only [encode_binaryValue] using h ⟨binaryValue x, binary_bound x⟩
  · intro h a
    exact h _

end NPOracle.RankSign
