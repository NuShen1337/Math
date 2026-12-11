import Theoretical.Circuits.OracleRoutingCircuit

/-! Raw binary encodings and total boundary behavior of the NAND controllers. -/
namespace NuSeal.OracleRoutingCircuit
open NandArithmetic

variable {L k w : Nat} (c₀ c₁ : Bits L) (menu : Bits k) (challenge : Bits w)
  (fillers : Fin L → Bits w) (decoded fair : Bool)

@[simp] theorem encode_menu_word :
    encode c₀ c₁ menu challenge fillers decoded fair ∘ menuSlot = menu := by
  funext i; simp []
@[simp] theorem encode_left_word :
    encode c₀ c₁ menu challenge fillers decoded fair ∘ leftSlot = c₀ := by
  funext i; simp []
@[simp] theorem encode_right_word :
    encode c₀ c₁ menu challenge fillers decoded fair ∘ rightSlot = c₁ := by
  funext i; simp []

theorem fillerEnable_encode (i : Fin L) :
    (fillerEnable i).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 =
      decide (i.val ≠ (menuIndex menu).val) := by
  rw [fillerEnable_eval, encode_menu_word]; rfl

theorem chosenMessage_encode (i : Fin L) :
    (chosenMessage i).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 =
      if i.val < (menuIndex menu).val then c₁ i else c₀ i := by
  rw [chosenMessage_eval, encode_menu_word]
  simp only [encode_right, encode_left]; rfl

theorem ciphertextVector_encode_flat (i : Fin (L*w)) :
    (ciphertextVector L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) i =
      if (unflatRow i).val = (menuIndex menu).val then challenge (unflatBit i)
      else fillers (unflatRow i) (unflatBit i) := by
  rw [ciphertextVector_eval, encode_menu_word]
  simp only [encode_challenge, encode_filler]; rfl

theorem ciphertextVector_encode (i : Fin L) (b : Fin w) :
    (ciphertextVector L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) (flat i b) =
      if i.val = (menuIndex menu).val then challenge b else fillers i b := by
  simp [ciphertextVector_encode_flat]

theorem orientedOutput_encode :
    (orientedOutput L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 =
      OrientedSampler.Experiment.orient
        (OrientedSampler.Experiment.slotBit c₀ (menuIndex menu))
        (OrientedSampler.Experiment.slotBit c₁ (menuIndex menu)) decoded fair := by
  rw [orientedOutput_eval, encode_menu_word, encode_left_word, encode_right_word]
  simp only [encode_outcome, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
  rfl

variable (j : Fin (2^k))

theorem fillerEnable_natWord (i : Fin L) :
    (fillerEnable i).eval (encode c₀ c₁ (natWord k j.val) challenge fillers decoded fair) 0 =
      decide (i.val ≠ j.val) := by
  rw [fillerEnable_encode, menuIndex_natWord]
theorem chosenMessage_natWord (i : Fin L) :
    (chosenMessage i).eval (encode c₀ c₁ (natWord k j.val) challenge fillers decoded fair) 0 =
      if i.val < j.val then c₁ i else c₀ i := by
  rw [chosenMessage_encode, menuIndex_natWord]
theorem ciphertextVector_natWord (i : Fin L) (b : Fin w) :
    (ciphertextVector L k w).eval (encode c₀ c₁ (natWord k j.val) challenge fillers decoded fair) (flat i b) =
      if i.val = j.val then challenge b else fillers i b := by
  rw [ciphertextVector_encode, menuIndex_natWord]
theorem orientedOutput_natWord :
    (orientedOutput L k w).eval (encode c₀ c₁ (natWord k j.val) challenge fillers decoded fair) 0 =
      OrientedSampler.Experiment.orient (OrientedSampler.Experiment.slotBit c₀ j)
        (OrientedSampler.Experiment.slotBit c₁ j) decoded fair := by
  rw [orientedOutput_encode, menuIndex_natWord]

/-- A raw padded menu never disables an actual filler encryption. -/
theorem fillerEnable_padded (h : L ≤ (menuIndex menu).val) (i : Fin L) :
    (fillerEnable i).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = true := by
  rw [fillerEnable_encode]
  exact decide_eq_true (by have := i.isLt; omega)

/-- Every filler in a padded invocation is chosen from the right endpoint. -/
theorem chosenMessage_padded (h : L ≤ (menuIndex menu).val) (i : Fin L) :
    (chosenMessage i).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = c₁ i := by
  rw [chosenMessage_encode, ite_eq_left (lt_of_lt_of_le i.isLt h)]

/-- Padded invocations use no challenge ciphertext bits. -/
theorem ciphertextVector_padded (h : L ≤ (menuIndex menu).val) (i : Fin L) (b : Fin w) :
    (ciphertextVector L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) (flat i b) =
      fillers i b := by
  rw [ciphertextVector_encode, ite_eq_right (by have := i.isLt; omega)]

/-- Padding produces the fair outcome even if decoder output is adversarial. -/
theorem orientedOutput_padded (h : L ≤ (menuIndex menu).val) :
    (orientedOutput L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = fair := by
  rw [orientedOutput_encode]
  simp [OrientedSampler.Experiment.slotBit, OrientedSampler.Experiment.orient, Nat.not_lt.mpr h]

/-- Explicit boundary cases; no positive-length assumptions are hidden. -/
theorem orientedOutput_zero_length (menu : Bits k) (challenge : Bits w)
    (fillers : Fin 0 → Bits w) (decoded fair : Bool) :
    (orientedOutput 0 k w).eval (encode Fin.elim0 Fin.elim0 menu challenge fillers decoded fair) 0 = fair := by
  apply orientedOutput_padded
  omega

@[simp] theorem menuIndex_zero (menu : Bits 0) : (menuIndex menu).val = 0 := rfl

theorem fillerEnable_zero_menu (c₀ c₁ : Bits L) (menu : Bits 0) (challenge : Bits w)
    (fillers : Fin L → Bits w) (decoded fair : Bool) (i : Fin L) :
    (fillerEnable i).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = decide (i.val ≠ 0) := by
  rw [fillerEnable_encode, menuIndex_zero]
theorem chosenMessage_zero_menu (c₀ c₁ : Bits L) (menu : Bits 0) (challenge : Bits w)
    (fillers : Fin L → Bits w) (decoded fair : Bool) (i : Fin L) :
    (chosenMessage i).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = c₀ i := by
  simp [chosenMessage_encode]

theorem ciphertextVector_zero_width (x : Raw L k 0) :
    (ciphertextVector L k 0).eval x = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

/-- The selected row equals the external challenge for every challenge bit. -/
theorem ciphertextVector_selected (i : Fin L) (h : i.val = (menuIndex menu).val) (b : Fin w) :
    (ciphertextVector L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) (flat i b) = challenge b := by
  rw [ciphertextVector_encode, ite_eq_left h]

/-- Other rows use exactly their runtime filler input. -/
theorem ciphertextVector_other (i : Fin L) (h : i.val ≠ (menuIndex menu).val) (b : Fin w) :
    (ciphertextVector L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) (flat i b) = fillers i b := by
  rw [ciphertextVector_encode, ite_eq_right h]

/-- Direct bridge to the original total oracle ciphertext semantics. -/
theorem ciphertextVector_oracle {Coin : Type*} [Fintype Coin]
    (E : OrientedSampler.Experiment L Coin (Bits w)) (coins : Fin L → Coin)
    (menu : Bits k) (challenge : Bits w) (decoded fair : Bool) (i : Fin L) (b : Fin w) :
    (ciphertextVector L k w).eval
      (encode c₀ c₁ menu challenge
        (fun a => E.encrypt (if a.val < (menuIndex menu).val then c₁ a else c₀ a) (coins a))
        decoded fair) (flat i b) =
      E.oracleCiphertext c₀ c₁ (menuIndex menu) challenge coins i b := by
  rw [ciphertextVector_encode]
  unfold OrientedSampler.Experiment.oracleCiphertext
  split <;> rfl


@[simp] theorem menuIndex_encode_natWord (j : Fin (2^k)) :
    menuIndex (encode c₀ c₁ (natWord k j.val) challenge fillers decoded fair ∘ menuSlot) = j := by
  rw [encode_menu_word, menuIndex_natWord]

theorem orientedOutput_equal
    (h : OrientedSampler.Experiment.slotBit c₀ (menuIndex menu) =
      OrientedSampler.Experiment.slotBit c₁ (menuIndex menu)) :
    (orientedOutput L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = fair := by
  rw [orientedOutput_encode]
  simp [OrientedSampler.Experiment.orient, h]

theorem orientedOutput_false_true
    (h0 : OrientedSampler.Experiment.slotBit c₀ (menuIndex menu) = false)
    (h1 : OrientedSampler.Experiment.slotBit c₁ (menuIndex menu) = true) :
    (orientedOutput L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = decoded := by
  rw [orientedOutput_encode, h0, h1]
  simp [OrientedSampler.Experiment.orient]

theorem orientedOutput_true_false
    (h0 : OrientedSampler.Experiment.slotBit c₀ (menuIndex menu) = true)
    (h1 : OrientedSampler.Experiment.slotBit c₁ (menuIndex menu) = false) :
    (orientedOutput L k w).eval (encode c₀ c₁ menu challenge fillers decoded fair) 0 = !decoded := by
  rw [orientedOutput_encode, h0, h1]
  simp [OrientedSampler.Experiment.orient]

end NuSeal.OracleRoutingCircuit
