import Theoretical.Hierarchy.Advice.AdaptiveParityBitsModel
import Theoretical.Hierarchy.Advice.AdaptiveParityFlatten
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

namespace NPOracle.AdaptiveParityFlatten

def bitEquiv {q : Nat} (width : Fin q → Nat) : (BitPosition width → Bool) ≃ (Transcript q × BlockWitnesses width) where
  toFun := decode
  invFun := encode
  left_inv bits := by
    funext i
    rcases i with i | ⟨i, slot⟩
    · rfl
    · cases slot <;> rfl
  right_inv parts := by
    rcases parts with ⟨guesses, witnesses⟩
    rfl

private theorem block_check_iff {n : Nat} (accepts : Transcript n → Bool) (guess : Bool) (witness : Bool × Transcript n) :
    blockCheck accepts guess witness = true ↔ validBlock accepts guess witness := by
  rcases witness with ⟨b, assignment⟩
  cases b
  · have negate (value : Bool) : (!value) = true ↔ value = false := by cases value <;> decide
    simp only [blockCheck, validBlock, Bool.false_eq_true, ite_false, Bool.and_eq_true, negate,
      List.all_eq_true, List.forall_mem_ofFn_iff]
    exact and_congr_right (fun _ => (funext_iff (f := assignment) (g := zeros n)).symm)
  · rfl

theorem check_bits_iff {q : Nat} {width : Fin q → Nat} (program : Program q width) (bits : BitPosition width → Bool) :
    checkBits program bits = true ↔ flatAccepts program (decode bits) := by
  simp only [checkBits, Bool.and_eq_true, flatAccepts, List.all_eq_true, List.forall_mem_ofFn_iff, id_eq, block_check_iff]

theorem bit_positions_bound {q : Nat} (width : Fin q → Nat) (bound : Nat) (hbound : ∀ i, width i ≤ bound) :
    Fintype.card (BitPosition width) ≤ q * (bound + 2) := by
  simp only [BitPosition, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_option]
  calc
    q + ∑ i, (width i + 1) ≤ q + ∑ _ : Fin q, (bound + 1) :=
      Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Nat.succ_le_succ (hbound i)) q
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change q + q * (bound + 1) = q * (bound + 2)
      ring

/-- The flattened machine needs only one ordinary Boolean witness string.
Its accepting predicate evaluates the original verifier and the canonical
dummy checks, with no nested oracle evaluation. -/
theorem adaptive_parity_flatten_bits {q : Nat} {width : Fin q → Nat} (program : Program q width) :
    ((eventCount (BitPosition width → Bool) (fun bits => checkBits program bits = true)) % 2 == 1) =
      program.output (truthfulReplies program) := by
  have h : eventCount (BitPosition width → Bool) (fun bits => checkBits program bits = true) =
      eventCount (Transcript q × BlockWitnesses width) (flatAccepts program) := by
    let e := bitEquiv width
    let f : {bits : BitPosition width → Bool // checkBits program bits = true} ≃
        {parts : Transcript q × BlockWitnesses width // flatAccepts program parts} :=
      { toFun := fun bits => ⟨e bits.val, (check_bits_iff program bits.val).mp bits.property⟩
        invFun := fun parts => ⟨e.symm parts.val, (check_bits_iff program _).mpr (by
          change flatAccepts program (e (e.symm parts.val))
          rw [e.apply_symm_apply]
          exact parts.property)⟩
        left_inv := fun bits => Subtype.ext (e.symm_apply_apply bits.val)
        right_inv := fun parts => Subtype.ext (e.apply_symm_apply parts.val) }
    rw [eventCount_card, eventCount_card, Nat.card_congr f]
  rw [h, adaptive_parity_flatten]

end NPOracle.AdaptiveParityFlatten
