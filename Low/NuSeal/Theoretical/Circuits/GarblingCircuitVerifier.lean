import Theoretical.Circuits.GarblingCircuit

/-! # Image and constant-guard NAND branches, with explicit gate bounds -/
set_option maxHeartbeats 2000000
namespace NuSeal.GarblingCircuit
open NandArithmetic Garbling
open scoped BigOperators

/-- The selected image bit is chosen by tag XOR mask, inside the NAND DAG. -/
def selectedImageCircuit {a r k : Nat} (mask : Bits a) (images : Fin a → Bool → Bits k)
    (i : Fin a) (j : Fin k) : Circuit (a*(1+r)+2) 1 :=
  chooseBit (bitCircuit mask i) (constant (fun _ => images i true j))
    (constant (fun _ => images i false j))

@[simp] theorem selectedImageCircuit_eval {a r k : Nat} (mask : Bits a)
    (images : Fin a → Bool → Bits k) (i : Fin a) (j : Fin k) (x : Raw a r) :
    (selectedImageCircuit mask images i j).eval (pinned x) 0 =
      images i (labelBits mask (labels x) i) j := by
  simp only [selectedImageCircuit, chooseBit_eval, bitCircuit_eval, constant_eval]
  cases labelBits mask (labels x) i <;> rfl

theorem selectedImageCircuit_gates_le {a r k : Nat} (mask : Bits a)
    (images : Fin a → Bool → Bits k) (i : Fin a) (j : Fin k) :
    (selectedImageCircuit (r := r) mask images i j).gates ≤ 9 := by
  simp only [selectedImageCircuit, chooseBit_gates, constant_gates]
  have := bitCircuit_gates_le (r := r) mask i
  omega

/-- Each coordinate computes the receiver's choice-zero message from its raw tape. -/
def imageCoordinate {a r k fg : Nat} (f : Bounded (1+r) k fg) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (i : Fin a) : Circuit (a*(1+r)+2) 1 :=
  Circuit.all (pin true) (fun j : Fin k =>
    equalBit ((firstCircuit f i).mapOutput (fun _ => j))
      (selectedImageCircuit mask images i j))

@[simp] theorem imageCoordinate_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (mask : Bits a) (images : Fin a → Bool → Bits k) (i : Fin a) (x : Raw a r) :
    (imageCoordinate f mask images i).eval (pinned x) 0 = true ↔
      first f false (labels x i).2 = images i (labelBits mask (labels x) i) := by
  simp only [imageCoordinate, Circuit.eval_all _ _ _ (pinned_pin x true), equalBit_eval,
    Circuit.eval_mapOutput, Function.comp_apply, firstCircuit_eval, selectedImageCircuit_eval]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

theorem imageCoordinate_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (mask : Bits a) (images : Fin a → Bool → Bits k) (i : Fin a) :
    (imageCoordinate f mask images i).gates ≤ k*(fg+16) := by
  rw [imageCoordinate, Circuit.gates_all]
  have hs : (∑ j : Fin k, (equalBit ((firstCircuit f i).mapOutput (fun _ => j))
      (selectedImageCircuit (r := r) mask images i j)).gates) ≤ k*(fg+14) := by
    calc
      _ ≤ ∑ _ : Fin k, (fg+14) := Finset.sum_le_sum fun j _ => by
        simp only [equalBit_gates, Circuit.gates_mapOutput]
        have := firstCircuit_gates_le f i
        have := selectedImageCircuit_gates_le (r := r) mask images i j
        omega
      _ = _ := by simp
  nlinarith

def imageCheck {a r k fg : Nat} (f : Bounded (1+r) k fg) (mask : Bits a)
    (images : Fin a → Bool → Bits k) : Circuit (a*(1+r)+2) 1 :=
  Circuit.all (pin true) (imageCoordinate f mask images)

@[simp] theorem imageCheck_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (mask : Bits a) (images : Fin a → Bool → Bits k) (x : Raw a r) :
    (imageCheck f mask images).eval (pinned x) 0 = true ↔
      ∀ i, first f false (labels x i).2 = images i (labelBits mask (labels x) i) := by
  simp only [imageCheck, Circuit.eval_all _ _ _ (pinned_pin x true), imageCoordinate_eval]

theorem imageCheck_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (mask : Bits a) (images : Fin a → Bool → Bits k) :
    (imageCheck f mask images).gates ≤ a*k*(fg+16)+2*a := by
  rw [imageCheck, Circuit.gates_all]
  have hs := Finset.sum_le_sum (fun (i : Fin a) (_ : i ∈ Finset.univ) =>
    imageCoordinate_gates_le f mask images i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith

/-- The guard checks image equality, not tape equality. Colliding valid tapes work. -/
def guardKeyCheck {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (selected : Fin a → Bits r) (i : Fin a) : Circuit (a*(1+r)+2) 1 :=
  Circuit.all (pin true) (fun j : Fin k =>
    equalBit ((firstCircuit f i).mapOutput (fun _ => j))
      (constant (fun _ => first f false (selected i) j)))

@[simp] theorem guardKeyCheck_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (selected : Fin a → Bits r) (i : Fin a) (x : Raw a r) :
    (guardKeyCheck f selected i).eval (pinned x) 0 = true ↔
      first f false (labels x i).2 = first f false (selected i) := by
  simp only [guardKeyCheck, Circuit.eval_all _ _ _ (pinned_pin x true), equalBit_eval,
    Circuit.eval_mapOutput, Function.comp_apply, firstCircuit_eval, constant_eval]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

theorem guardKeyCheck_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (selected : Fin a → Bits r) (i : Fin a) :
    (guardKeyCheck f selected i).gates ≤ k*(fg+7) := by
  rw [guardKeyCheck, Circuit.gates_all]
  have hs : (∑ j : Fin k, (equalBit ((firstCircuit f i).mapOutput (fun _ => j))
      (constant (fun _ => first f false (selected i) j))).gates) ≤ k*(fg+5) := by
    calc
      _ ≤ ∑ _ : Fin k, (fg+5) := Finset.sum_le_sum fun j _ => by
        simp only [equalBit_gates, Circuit.gates_mapOutput, constant_gates]
        have := firstCircuit_gates_le f i
        omega
      _ = _ := by simp
  nlinarith

def guardCoordinate {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (tags : Bits a) (selected : Fin a → Bits r) (i : Fin a) : Circuit (a*(1+r)+2) 1 :=
  ((equalBit (tagCircuit i) (constant (fun _ => tags i))).fanout
    (guardKeyCheck f selected i)).comp Circuit.and

@[simp] theorem guardCoordinate_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (tags : Bits a) (selected : Fin a → Bits r) (i : Fin a) (x : Raw a r) :
    (guardCoordinate f tags selected i).eval (pinned x) 0 = true ↔
      (labels x i).1 = tags i ∧ first f false (labels x i).2 = first f false (selected i) := by
  simp only [guardCoordinate, Circuit.eval_comp, Circuit.eval_and, Circuit.eval_fanout]
  rw [Bool.and_eq_true]
  change ((equalBit _ _).eval (pinned x) 0 = true ∧
    (guardKeyCheck f selected i).eval (pinned x) 0 = true) ↔ _
  rw [equalBit_eval, tagCircuit_eval, constant_eval, guardKeyCheck_eval]

theorem guardCoordinate_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (tags : Bits a) (selected : Fin a → Bits r) (i : Fin a) :
    (guardCoordinate f tags selected i).gates ≤ k*(fg+7)+7 := by
  simp only [guardCoordinate, Circuit.gates_comp, Circuit.gates_fanout, equalBit_gates,
    tagCircuit_gates, constant_gates, Circuit.gates_and]
  have := guardKeyCheck_gates_le f selected i
  omega

def guardCheck {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (tags : Bits a) (selected : Fin a → Bits r) : Circuit (a*(1+r)+2) 1 :=
  Circuit.all (pin true) (guardCoordinate f tags selected)

@[simp] theorem guardCheck_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (tags : Bits a) (selected : Fin a → Bits r) (x : Raw a r) :
    (guardCheck f tags selected).eval (pinned x) 0 = true ↔
      ∀ i, (labels x i).1 = tags i ∧ first f false (labels x i).2 = first f false (selected i) := by
  simp only [guardCheck, Circuit.eval_all _ _ _ (pinned_pin x true), guardCoordinate_eval]

theorem guardCheck_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (tags : Bits a) (selected : Fin a → Bits r) :
    (guardCheck f tags selected).gates ≤ a*k*(fg+7)+9*a := by
  rw [guardCheck, Circuit.gates_all]
  have hs := Finset.sum_le_sum (fun (i : Fin a) (_ : i ∈ Finset.univ) =>
    guardCoordinate_gates_le f tags selected i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith

/-- One accept bit precedes the result bundle. The empty result remains distinguishable from rejection. -/
def decodeOutput {o : Nat} (x : Bits (1+o)) : Option (Bits o) :=
  if x ((0 : Fin 1).castAdd o) then some (fun i => x (i.natAdd 1)) else none

@[simp] theorem decodeOutput_fanout {n o : Nat} (c : Circuit n 1) (v : Circuit n o)
    (x : Bits n) :
    decodeOutput ((c.fanout v).eval x) = if c.eval x 0 then some (v.eval x) else none := by
  simp [decodeOutput]

/-- Canonical encoding clears every payload bit when the result is rejected. -/
def encodeOutput {o : Nat} : Option (Bits o) → Bits (1+o)
  | none => fun _ => false
  | some v => Fin.append (fun _ : Fin 1 => true) v

@[simp] theorem decodeOutput_encode {o : Nat} (v : Option (Bits o)) :
    decodeOutput (encodeOutput v) = v := by
  cases v <;> simp [encodeOutput, decodeOutput]

/-- Retain the acceptance wire and mask each value bit using that same shared
wire. Rejected encoded outputs are identical, not merely equal after decoding. -/
def pack {n o : Nat} (c : Circuit n 1) (v : Circuit n o) : Circuit n (1+o) :=
  (c.fanout v).comp
    ((Circuit.select (fun _ : Fin 1 => (0 : Fin 1).castAdd o)).fanout
      (Circuit.bundle (fun i : Fin o => Circuit.and.relabel
        (fun j => if j = 0 then (0 : Fin 1).castAdd o else i.natAdd 1))))

@[simp] theorem pack_eval {n o : Nat} (c : Circuit n 1) (v : Circuit n o) (x : Bits n) :
    (pack c v).eval x =
      Fin.append (fun _ : Fin 1 => c.eval x 0) (fun i => c.eval x 0 && v.eval x i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [pack, Function.comp_def]
  · simp [pack, Function.comp_def]

@[simp] theorem pack_gates {n o : Nat} (c : Circuit n 1) (v : Circuit n o) :
    (pack c v).gates = c.gates+v.gates+2*o := by
  simp [pack]
  omega

theorem pack_eval_encoded {n o : Nat} (c : Circuit n 1) (v : Circuit n o) (x : Bits n) :
    (pack c v).eval x = encodeOutput (if c.eval x 0 then some (v.eval x) else none) := by
  rw [pack_eval]
  cases h : c.eval x 0 <;> simp [encodeOutput]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

@[simp] theorem decodeOutput_pack {n o : Nat} (c : Circuit n 1) (v : Circuit n o) (x : Bits n) :
    decodeOutput ((pack c v).eval x) = if c.eval x 0 then some (v.eval x) else none := by
  rw [pack_eval_encoded, decodeOutput_encode]

abbrev Syntax (a r k o cg : Nat) := Program a (Bits r) (Bits k) (Bounded a o cg) (Bits o)

/-- Public gate capacity is independent of program contents and sampled constants. -/
def gateCapacity (a k o fg cg : Nat) := a*k*(fg+16)+9*a+cg+2*o

/-- Both branches are ordinary multi-output NAND circuits, with no semantic correctness field. -/
def programCircuit {a r k o fg cg : Nat} (f : Bounded (1+r) k fg) :
    Syntax a r k o cg → Circuit (a*(1+r)+2) (1+o)
  | .image c mask images => pack (imageCheck f mask images) ((bitsCircuit mask).comp c.val)
  | .guard value tags selected => pack (guardCheck f tags selected) (constant value)

/-- Exact total semantics on every raw fixed-width label word. -/
theorem programCircuit_eval {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) (x : Raw a r) :
    decodeOutput ((programCircuit f p).eval (pinned x)) =
      p.eval (first f) evaluate parse x := by
  cases p with
  | image c mask images =>
    simp only [programCircuit, decodeOutput_pack, Circuit.eval_comp, bitsCircuit_eval,
      Program.eval, parseAndRun, parse, Option.bind_some, imageVerifier, imageCheck_eval, evaluate]
  | guard value tags selected =>
    simp only [programCircuit, decodeOutput_pack, constant_eval, Program.eval, parseAndRun,
      parse, Option.bind_some, constantGuard, guardCheck_eval]

/-- Canonical option semantics also hold before decoding, for every actual output bit. -/
theorem programCircuit_encoded {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) (x : Raw a r) :
    (programCircuit f p).eval (pinned x) = encodeOutput (p.eval (first f) evaluate parse x) := by
  cases p with
  | image c mask images =>
    simp only [programCircuit, pack_eval_encoded, Circuit.eval_comp, bitsCircuit_eval,
      Program.eval, parseAndRun, parse, Option.bind_some, imageVerifier, imageCheck_eval, evaluate]
  | guard value tags selected =>
    simp only [programCircuit, pack_eval_encoded, constant_eval, Program.eval, parseAndRun,
      parse, Option.bind_some, constantGuard, guardCheck_eval]

theorem programCircuit_gates_le {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) : (programCircuit f p).gates ≤ gateCapacity a k o fg cg := by
  cases p with
  | image c mask images =>
    simp only [programCircuit, pack_gates, Circuit.gates_comp]
    have hi := imageCheck_gates_le f mask images
    have hb := bitsCircuit_gates_le (r := r) mask
    have hc := c.property
    unfold gateCapacity
    omega
  | guard value tags selected =>
    simp only [programCircuit, pack_gates, constant_gates, Nat.add_zero]
    have hg := guardCheck_gates_le f tags selected
    unfold gateCapacity
    nlinarith

end NuSeal.GarblingCircuit
