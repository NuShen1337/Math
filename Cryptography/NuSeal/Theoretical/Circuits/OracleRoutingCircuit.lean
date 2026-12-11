import Theoretical.Source.SourceCircuitSums
import Theoretical.Source.SourceCircuitChecks
import Theoretical.Probability.OrientedSampler

/-! Fixed-public-dimension NAND routing for the single-challenge oracle.
All payloads, the raw binary menu, challenge, fillers, and outcomes are inputs. -/
set_option maxHeartbeats 4000000
namespace NuSeal.OracleRoutingCircuit
open NandArithmetic
open scoped BigOperators

abbrev Bits (n : Nat) := Fin n → Bool
abbrev inputs (L k w : Nat) := L + (L + (k + (w + (L * w + 2))))
abbrev Raw (L k w : Nat) := Bits (inputs L k w)

def leftSlot {L k w : Nat} (i : Fin L) : Fin (inputs L k w) :=
  i.castAdd (L + (k + (w + (L * w + 2))))
def rightSlot {L k w : Nat} (i : Fin L) : Fin (inputs L k w) :=
  (i.castAdd (k + (w + (L * w + 2)))).natAdd L
def menuSlot {L k w : Nat} (i : Fin k) : Fin (inputs L k w) :=
  ((i.castAdd (w + (L * w + 2))).natAdd L).natAdd L
def challengeSlot {L k w : Nat} (i : Fin w) : Fin (inputs L k w) :=
  (((i.castAdd (L * w + 2)).natAdd k).natAdd L).natAdd L
def fillerFlatSlot {L k w : Nat} (i : Fin (L * w)) : Fin (inputs L k w) :=
  ((((i.castAdd 2).natAdd w).natAdd k).natAdd L).natAdd L
def outcomeSlot (L k w : Nat) (i : Fin 2) : Fin (inputs L k w) :=
  ((((i.natAdd (L * w)).natAdd w).natAdd k).natAdd L).natAdd L

def flat {L w : Nat} (i : Fin L) (b : Fin w) : Fin (L * w) :=
  ⟨i.val * w + b.val, by have := i.isLt; have := b.isLt; nlinarith⟩
def unflatRow {L w : Nat} (i : Fin (L * w)) : Fin L :=
  ⟨i.val / w, (Nat.div_lt_iff_lt_mul (by have := i.isLt; nlinarith)).2 i.isLt⟩
def unflatBit {L w : Nat} (i : Fin (L * w)) : Fin w :=
  ⟨i.val % w, Nat.mod_lt _ (by have := i.isLt; nlinarith)⟩

@[simp] theorem unflatRow_flat {L w : Nat} (i : Fin L) (b : Fin w) :
    unflatRow (flat i b) = i := by
  apply Fin.ext
  change (i.val * w + b.val) / w = i.val
  have hw : 0 < w := Nat.zero_lt_of_lt b.isLt
  rw [Nat.mul_comm i.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
@[simp] theorem unflatBit_flat {L w : Nat} (i : Fin L) (b : Fin w) :
    unflatBit (flat i b) = b := by apply Fin.ext; simp [unflatBit, flat, Nat.mod_eq_of_lt b.isLt]
@[simp] theorem flat_unflat {L w : Nat} (i : Fin (L * w)) :
    flat (unflatRow i) (unflatBit i) = i := by
  apply Fin.ext
  change i.val / w * w + i.val % w = i.val
  simpa [Nat.mul_comm] using Nat.div_add_mod i.val w

def encode {L k w : Nat} (c₀ c₁ : Bits L) (menu : Bits k) (challenge : Bits w)
    (fillers : Fin L → Bits w) (decoded fair : Bool) : Raw L k w :=
  Fin.append c₀ (Fin.append c₁ (Fin.append menu (Fin.append challenge
    (Fin.append (fun i => fillers (unflatRow i) (unflatBit i))
      (fun i : Fin 2 => if i = 0 then decoded else fair)))))

@[simp] theorem encode_left {L k w : Nat} (c₀ c₁ : Bits L) (m : Bits k) (ch : Bits w)
    (f : Fin L → Bits w) (d r : Bool) (i : Fin L) :
    encode c₀ c₁ m ch f d r (leftSlot i) = c₀ i := by simp [encode, leftSlot]
@[simp] theorem encode_right {L k w : Nat} (c₀ c₁ : Bits L) (m : Bits k) (ch : Bits w)
    (f : Fin L → Bits w) (d r : Bool) (i : Fin L) :
    encode c₀ c₁ m ch f d r (rightSlot i) = c₁ i := by simp [encode, rightSlot]
@[simp] theorem encode_menu {L k w : Nat} (c₀ c₁ : Bits L) (m : Bits k) (ch : Bits w)
    (f : Fin L → Bits w) (d r : Bool) (i : Fin k) :
    encode c₀ c₁ m ch f d r (menuSlot i) = m i := by simp [encode, menuSlot]
@[simp] theorem encode_challenge {L k w : Nat} (c₀ c₁ : Bits L) (m : Bits k) (ch : Bits w)
    (f : Fin L → Bits w) (d r : Bool) (i : Fin w) :
    encode c₀ c₁ m ch f d r (challengeSlot i) = ch i := by simp [encode, challengeSlot]
@[simp] theorem encode_filler {L k w : Nat} (c₀ c₁ : Bits L) (m : Bits k) (ch : Bits w)
    (f : Fin L → Bits w) (d r : Bool) (i : Fin (L*w)) :
    encode c₀ c₁ m ch f d r (fillerFlatSlot i) = f (unflatRow i) (unflatBit i) := by
  simp [encode, fillerFlatSlot]
@[simp] theorem encode_outcome {L k w : Nat} (c₀ c₁ : Bits L) (m : Bits k) (ch : Bits w)
    (f : Fin L → Bits w) (d r : Bool) (i : Fin 2) :
    encode c₀ c₁ m ch f d r (outcomeSlot L k w i) = if i = 0 then d else r := by
  simp [encode, outcomeSlot]

def menuIndex {k : Nat} (menu : Bits k) : Fin (2^k) := ⟨wordValue menu, wordValue_lt menu⟩
@[simp] theorem menuIndex_natWord (k : Nat) (j : Fin (2^k)) :
    menuIndex (natWord k j.val) = j := by apply Fin.ext; exact wordValue_natWord k _ j.isLt

/-- Both constants are synthesized from a genuine unrestricted input. -/
def constants {n : Nat} (seed : Fin n) : Circuit n 2 :=
  (((Circuit.select (fun _ : Fin 1 => seed)).fanout
    (Circuit.not.relabel (fun _ => seed))).comp Circuit.nand).comp
      (Circuit.not.fanout (Circuit.select id))
@[simp] theorem constants_eval {n : Nat} (seed : Fin n) (x : Bits n) :
    (constants seed).eval x = fun i : Fin 2 => i.val == 1 := by
  funext i; fin_cases i <;> simp [constants, Fin.append, Fin.addCases, Function.comp_def]
@[simp] theorem constants_gates {n : Nat} (seed : Fin n) : (constants seed).gates = 3 := by
  simp [constants]

def constant {L k w : Nat} (b : Bool) : Circuit (inputs L k w) 1 :=
  (constants (outcomeSlot L k w 0)).mapOutput (fun _ => if b then 1 else 0)
@[simp] theorem constant_eval {L k w : Nat} (b : Bool) (x : Raw L k w) :
    (constant b).eval x 0 = b := by cases b <;> simp [constant]
@[simp] theorem constant_gates {L k w : Nat} (b : Bool) :
    (constant (L:=L) (k:=k) (w:=w) b).gates = 3 := by simp [constant]

def pinned {n : Nat} (x : Bits n) : Bits (n+2) := Fin.append x (fun i : Fin 2 => i.val == 1)
def one (n : Nat) : Fin (n+2) := (1 : Fin 2).natAdd n
@[simp] theorem pinned_left {n : Nat} (x : Bits n) (i : Fin n) :
    pinned x (i.castAdd 2) = x i := by simp [pinned]
@[simp] theorem pinned_one {n : Nat} (x : Bits n) : pinned x (one n) = true := by simp [pinned, one]

def pin (L k w : Nat) : Circuit (inputs L k w) (inputs L k w+2) :=
  (Circuit.select id).fanout (constants (outcomeSlot L k w 0))
@[simp] theorem pin_eval (L k w : Nat) (x : Raw L k w) : (pin L k w).eval x = pinned x := by
  simp [pin, pinned]
@[simp] theorem pin_gates (L k w : Nat) : (pin L k w).gates = 3 := by simp [pin]

def menuCircuit (L k w : Nat) : Circuit (inputs L k w+2) k :=
  Circuit.select (fun i => (menuSlot i).castAdd 2)
@[simp] theorem menuCircuit_eval (L k w : Nat) (x : Raw L k w) :
    (menuCircuit L k w).eval (pinned x) = x ∘ menuSlot := by funext i; simp [menuCircuit]
@[simp] theorem menuCircuit_gates (L k w : Nat) : (menuCircuit L k w).gates = 0 := rfl

/-- Out-of-range public indices compile to false, never an enumerated menu. -/
def eqIndex (L k w i : Nat) : Circuit (inputs L k w) 1 :=
  if i < 2^k then (pin L k w).comp
    (Circuit.checkEQ (one (inputs L k w)) (menuCircuit L k w)
      (Circuit.constWord (one (inputs L k w)) k i)) else constant false

def ltIndex (L k w i : Nat) : Circuit (inputs L k w) 1 :=
  if i < 2^k then ((pin L k w).comp
    (Circuit.checkLE (one (inputs L k w)) (menuCircuit L k w)
      (Circuit.constWord (one (inputs L k w)) k i))).comp Circuit.not else constant false

theorem eqIndex_eval (L k w i : Nat) (x : Raw L k w) :
    (eqIndex L k w i).eval x 0 = decide (i = wordValue (x ∘ menuSlot)) := by
  by_cases hi : i < 2^k
  · apply Bool.eq_iff_iff.mpr
    simp only [eqIndex, ite_eq_left hi, Circuit.eval_comp, pin_eval]
    rw [Circuit.eval_checkEQ _ _ _ _ (pinned_one x), menuCircuit_eval,
      Circuit.eval_constWord _ _ _ _ (pinned_one x), wordValue_natWord k i hi]
    simp only [decide_eq_true_eq]
    exact eq_comm
  · have hm := wordValue_lt (x ∘ (menuSlot (L:=L) (w:=w)))
    have hne : i ≠ wordValue (x ∘ menuSlot) := by omega
    simp [eqIndex, hi, hne]

theorem ltIndex_eval (L k w i : Nat) (x : Raw L k w) :
    (ltIndex L k w i).eval x 0 = decide (i < wordValue (x ∘ menuSlot)) := by
  by_cases hi : i < 2^k
  · apply Bool.eq_iff_iff.mpr
    simp only [ltIndex, ite_eq_left hi, Circuit.eval_comp, Circuit.eval_not, pin_eval,
      Bool.not_eq_true']
    rw [← Bool.not_eq_true, Circuit.eval_checkLE _ _ _ _ (pinned_one x), menuCircuit_eval,
      Circuit.eval_constWord _ _ _ _ (pinned_one x), wordValue_natWord k i hi]
    simp only [decide_eq_true_eq]
    omega
  · have hm := wordValue_lt (x ∘ (menuSlot (L:=L) (w:=w)))
    have hnot : ¬i < wordValue (x ∘ menuSlot) := by omega
    simp [ltIndex, hi, hnot]

theorem eqIndex_gates_le (L k w i : Nat) : (eqIndex L k w i).gates ≤ 40*k+7 := by
  unfold eqIndex; split <;> simp ; omega
theorem ltIndex_gates_le (L k w i : Nat) : (ltIndex L k w i).gates ≤ 20*k+5 := by
  unfold ltIndex; split <;> simp ; omega


/-- A composition helper with selector, true branch, false branch ordering. -/
def mux {n : Nat} (s a b : Circuit n 1) : Circuit n 1 :=
  (s.fanout (a.fanout b)).comp Circuit.mux
@[simp] theorem mux_eval {n : Nat} (s a b : Circuit n 1) (x : Bits n) :
    (mux s a b).eval x 0 = if s.eval x 0 then a.eval x 0 else b.eval x 0 := by
  simp [mux, Fin.append, Fin.addCases]
@[simp] theorem mux_gates {n : Nat} (s a b : Circuit n 1) :
    (mux s a b).gates = s.gates + a.gates + b.gates + 8 := by simp [mux]; omega

def fillerEnable {L k w : Nat} (i : Fin L) : Circuit (inputs L k w) 1 :=
  (eqIndex L k w i.val).comp Circuit.not

def chosenMessage {L k w : Nat} (i : Fin L) : Circuit (inputs L k w) 1 :=
  mux (ltIndex L k w i.val) (Circuit.select (fun _ => rightSlot i))
    (Circuit.select (fun _ => leftSlot i))

theorem fillerEnable_eval {L k w : Nat} (i : Fin L) (x : Raw L k w) :
    (fillerEnable i).eval x 0 = decide (i.val ≠ wordValue (x ∘ menuSlot)) := by
  simp [fillerEnable, eqIndex_eval]
theorem chosenMessage_eval {L k w : Nat} (i : Fin L) (x : Raw L k w) :
    (chosenMessage i).eval x 0 =
      if i.val < wordValue (x ∘ menuSlot) then x (rightSlot i) else x (leftSlot i) := by
  simp [chosenMessage, ltIndex_eval, Function.comp_def]

theorem fillerEnable_gates_le {L k w : Nat} (i : Fin L) :
    (fillerEnable (k:=k) (w:=w) i).gates ≤ 40*k+8 := by
  have := eqIndex_gates_le L k w i.val
  simp only [fillerEnable, Circuit.gates_comp, Circuit.gates_not]
  omega
theorem chosenMessage_gates_le {L k w : Nat} (i : Fin L) :
    (chosenMessage (k:=k) (w:=w) i).gates ≤ 20*k+13 := by
  have := ltIndex_gates_le L k w i.val
  simp only [chosenMessage, mux_gates, Circuit.gates_select]
  omega

/-- Challenge insertion changes exactly the matching actual slot. -/
def ciphertextBit {L k w : Nat} (i : Fin (L*w)) : Circuit (inputs L k w) 1 :=
  mux (eqIndex L k w (unflatRow i).val)
    (Circuit.select (fun _ => challengeSlot (unflatBit i)))
    (Circuit.select (fun _ => fillerFlatSlot i))
def ciphertextVector (L k w : Nat) : Circuit (inputs L k w) (L*w) :=
  Circuit.bundle ciphertextBit

theorem ciphertextBit_eval {L k w : Nat} (i : Fin (L*w)) (x : Raw L k w) :
    (ciphertextBit i).eval x 0 =
      if (unflatRow i).val = wordValue (x ∘ menuSlot) then x (challengeSlot (unflatBit i))
      else x (fillerFlatSlot i) := by simp [ciphertextBit, eqIndex_eval, Function.comp_def]
theorem ciphertextVector_eval (L k w : Nat) (x : Raw L k w) (i : Fin (L*w)) :
    (ciphertextVector L k w).eval x i =
      if (unflatRow i).val = wordValue (x ∘ menuSlot) then x (challengeSlot (unflatBit i))
      else x (fillerFlatSlot i) := by simp [ciphertextVector, ciphertextBit_eval]

theorem ciphertextBit_gates_le {L k w : Nat} (i : Fin (L*w)) :
    (ciphertextBit (k:=k) i).gates ≤ 40*k+15 := by
  have := eqIndex_gates_le L k w (unflatRow i).val
  simp only [ciphertextBit, mux_gates, Circuit.gates_select]
  omega
theorem ciphertextVector_gates_le (L k w : Nat) :
    (ciphertextVector L k w).gates ≤ L*w*(40*k+15) := by
  simp only [ciphertextVector, Circuit.gates_bundle]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ciphertextBit_gates_le (k:=k) i)

/-- Disjunction with an internally synthesized false base, also for L=0. -/
def any {L k w : Nat} : {r : Nat} → (Fin r → Circuit (inputs L k w) 1) → Circuit (inputs L k w) 1
  | 0, _ => constant false
  | r+1, cs => ((any (fun i => cs i.castSucc)).fanout (cs (Fin.last r))).comp Circuit.or

theorem any_eval {L k w r : Nat} (cs : Fin r → Circuit (inputs L k w) 1) (x : Raw L k w) :
    (any cs).eval x 0 = true ↔ ∃ i, (cs i).eval x 0 = true := by
  induction r with
  | zero => simp [any]
  | succ r ih =>
    simp only [any, Circuit.eval_comp, Circuit.eval_or, Circuit.eval_fanout]
    change ((any (fun i => cs i.castSucc)).eval x 0 || (cs (Fin.last r)).eval x 0) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi⟩ | hi)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last r, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · exact Or.inr
      · exact fun hj => Or.inl ⟨j, hj⟩

theorem any_gates {L k w r : Nat} (cs : Fin r → Circuit (inputs L k w) 1) :
    (any cs).gates = (∑ i, (cs i).gates) + 3*r+3 := by
  induction r with
  | zero => simp [any]
  | succ r ih => simp [any, ih, Fin.sum_univ_castSucc]; omega

/-- Default-false lookup over actual payload slots; never over the padded menu. -/
def selectedBit (L k w : Nat) (right : Bool) : Circuit (inputs L k w) 1 :=
  any (fun i : Fin L => ((eqIndex L k w i.val).fanout
    (Circuit.select (fun _ : Fin 1 => if right then rightSlot i else leftSlot i))).comp Circuit.and)

theorem selectedBit_eval (L k w : Nat) (right : Bool) (x : Raw L k w) :
    (selectedBit L k w right).eval x 0 =
      OrientedSampler.Experiment.slotBit
        (fun i => x (if right then rightSlot i else leftSlot i)) (menuIndex (x ∘ menuSlot)) := by
  apply Bool.eq_iff_iff.mpr
  rw [selectedBit, any_eval]
  simp only [Circuit.eval_andPair, eqIndex_eval, Circuit.eval_select, Function.comp_apply,
    Bool.and_eq_true, decide_eq_true_eq]
  unfold OrientedSampler.Experiment.slotBit menuIndex
  by_cases h : wordValue (x ∘ menuSlot) < L
  · rw [dite_eq_left h]
    constructor
    · rintro ⟨i, hi, hb⟩
      have heq : i = (⟨wordValue (x ∘ menuSlot), h⟩ : Fin L) := Fin.ext hi
      simpa [heq] using hb
    · intro hb
      exact ⟨⟨wordValue (x ∘ menuSlot), h⟩, rfl, hb⟩
  · rw [dite_eq_right h]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨i, hi, _⟩
    exact h (hi ▸ i.isLt)

theorem selectedBit_gates_le (L k w : Nat) (right : Bool) :
    (selectedBit L k w right).gates ≤ L*(40*k+12)+3 := by
  simp only [selectedBit, any_gates, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, Circuit.gates_and, Nat.add_zero]
  have hs : (∑ i : Fin L, ((eqIndex L k w i.val).gates + 2)) ≤ L*(40*k+9) := by
    have hc (i : Fin L) : (eqIndex L k w i.val).gates+2 ≤ 40*k+9 := by
      have := eqIndex_gates_le L k w i.val; omega
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  nlinarith

/-- Unequal endpoints use decoded XOR left; equal endpoints use the fair bit. -/
def orientBits : Circuit 4 1 :=
  mux (Circuit.xor.relabel (fun i => if i=0 then 0 else 1))
    (Circuit.xor.relabel (fun i => if i=0 then 2 else 0))
    (Circuit.select (fun _ => 3))
theorem orientBits_eval (x : Bits 4) :
    orientBits.eval x 0 = OrientedSampler.Experiment.orient (x 0) (x 1) (x 2) (x 3) := by
  simp [orientBits, OrientedSampler.Experiment.orient, Function.comp_def]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
@[simp] theorem orientBits_gates : orientBits.gates = 16 := by simp [orientBits]

def orientedOutput (L k w : Nat) : Circuit (inputs L k w) 1 :=
  ((selectedBit L k w false).fanout ((selectedBit L k w true).fanout
    (Circuit.select (outcomeSlot L k w)))).comp orientBits

theorem orientedOutput_eval (L k w : Nat) (x : Raw L k w) :
    (orientedOutput L k w).eval x 0 = OrientedSampler.Experiment.orient
      (OrientedSampler.Experiment.slotBit (x ∘ leftSlot) (menuIndex (x ∘ menuSlot)))
      (OrientedSampler.Experiment.slotBit (x ∘ rightSlot) (menuIndex (x ∘ menuSlot)))
      (x (outcomeSlot L k w 0)) (x (outcomeSlot L k w 1)) := by
  simp only [orientedOutput, Circuit.eval_comp, orientBits_eval, Circuit.eval_fanout,
    Circuit.eval_select]
  change OrientedSampler.Experiment.orient ((selectedBit L k w false).eval x 0)
    ((selectedBit L k w true).eval x 0) (x (outcomeSlot L k w 0))
      (x (outcomeSlot L k w 1)) = _
  simp only [selectedBit_eval, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem orientedOutput_gates_le (L k w : Nat) :
    (orientedOutput L k w).gates ≤ 2*L*(40*k+12)+22 := by
  have h0 := selectedBit_gates_le L k w false
  have h1 := selectedBit_gates_le L k w true
  simp only [orientedOutput, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_select,
    orientBits_gates]
  nlinarith

end NuSeal.OracleRoutingCircuit
