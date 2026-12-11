import Theoretical.Tiling.TilingPredecessorTMModel
import Theoretical.Machines.Circuits.FormulaWireBlockTM
import Theoretical.Machines.Circuits.FormulaSpliceTM

namespace NPOracle.GridTiling.TilingPredecessorTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private theorem image_borrow (b a initial : FormulaWireBlockTM.Cfg) :
    StackPhaseLink.image borrowPhase (tapes initial a) b =
    ⟨some (b.l.elim .afterBorrow Label.borrow), .inl b.var, tapes b a⟩ := by
  have injective : Function.Injective borrowPhase.slot := by intro x y h; cases h; rfl
  have h := StackPhaseLink.place_agrees borrowPhase injective (tapes initial a) (tapes b a)
    b.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | borrow k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem image_atom (b a initial : FormulaWireBlockTM.Cfg) :
    StackPhaseLink.image atomPhase (tapes b initial) a =
    ⟨some (a.l.elim .afterAtom Label.atom), .inl a.var, tapes b a⟩ := by
  have injective : Function.Injective atomPhase.slot := by intro x y h; cases h; rfl
  have h := StackPhaseLink.place_agrees atomPhase injective (tapes b initial) (tapes b a)
    a.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | atom k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def args (b a : FormulaWireBlockTM.Cfg) : FormulaSpliceTM.Field → List Bool
  | .first => a.stk .output
  | .second => b.stk .output
  | .third => []

private theorem splice_injective : Function.Injective splicePhase.slot := by
  intro x y h
  cases x <;> cases y <;> try cases h <;> try rfl
  all_goals
    first
    | rename_i f g; cases f <;> cases g <;> cases h <;> rfl
    | rename_i f; cases f <;> cases h

private theorem image_splice (b a : FormulaWireBlockTM.Cfg) (l : Option FormulaSpliceTM.Label)
    (s : FormulaSpliceTM.Tapes) (arg : s.argument = args b a) :
    StackPhaseLink.image splicePhase (tapes b a) (FormulaSpliceTM.config l s) =
    ⟨some (l.elim .done Label.splice), .inr none, tapes b a s⟩ := by
  have h := StackPhaseLink.place_agrees splicePhase splice_injective (tapes b a) (tapes b a s)
    (FormulaSpliceTM.config l s).stk (fun k => by
      cases k with
      | argument f =>
        cases f with
        | first =>
          change a.stk .output = s.argument .first
          rw [arg]
          rfl
        | second =>
          change b.stk .output = s.argument .second
          rw [arg]
          rfl
        | third => rfl
      | _ => rfl) (fun k missing => by
      cases k with
      | splice k =>
        cases k with
        | argument f =>
          cases f with
          | third => exact False.elim (missing ⟨.argument .third, rfl⟩)
          | _ => rfl
        | pattern => exact False.elim (missing ⟨.pattern, rfl⟩)
        | saved => exact False.elim (missing ⟨.saved, rfl⟩)
        | reversed => exact False.elim (missing ⟨.reversed, rfl⟩)
        | output => exact False.elim (missing ⟨.output, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def atomWire (i : Nat) : FormulaWireBlockTM.Cfg :=
  FormulaWireBlockTM.config none FormulaWireBlockTM.clear
    { index := List.replicate (i + 1) (), output := TilingFormulaEncoding.wire i }

private theorem load_splice (b : FormulaWireBlockTM.Cfg) (i : Nat) :
    step ⟨some .afterAtom, .inl FormulaWireBlockTM.clear, tapes b (FormulaWireBlockTM.final i [some true])⟩ =
      some ⟨some (.splice .read), .inr none, tapes b (atomWire i) { pattern := xorPattern }⟩ := by
  simp [step, instructions, TM2.step, TM2.stepAux, xorPattern, discardHeader, pushPattern, literalPieces,
    TilingLegalTM.orPair, TilingComparisonTM.pairHeader, TilingComparisonTM.orHeader, TilingComparisonTM.andHeader,
    TilingLegalTM.negTag, unary, List.replicate_succ, tapes, FormulaWireBlockTM.final, atomWire,
    FormulaWireBlockTM.formulaBits, FormulaWireBlockTM.arguments, FormulaWireBlockTM.config,
    FormulaSpliceTM.ready, FormulaSpliceTM.config, spliceTapes, TilingFormulaEncoding.wire, Function.update]
  funext k
  cases k with
  | splice k => cases k with | argument f => cases f <;> rfl | _ => rfl
  | borrow k | atom k => cases k <;> rfl

private theorem expanded_literals (a : FormulaSpliceTM.Field → List Bool) (bits : List Bool) :
    FormulaSpliceTM.expand a (literalPieces bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simpa [FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, literalPieces] using congrArg (b :: ·) ih

private theorem both_bytes (p q : List Bool) :
    TilingFormulaEncoding.both p q = TilingComparisonTM.pairHeader ++ p ++ q := by
  simp [TilingFormulaEncoding.both, TilingFormulaEncoding.all, TilingComparisonTM.pairHeader,
    TilingComparisonTM.andHeader, List.finRange_succ, List.append_assoc]

private theorem either_bytes (p q : List Bool) :
    TilingFormulaEncoding.either p q = TilingLegalTM.orPair ++ p ++ q := by
  simp [TilingFormulaEncoding.either, TilingFormulaEncoding.any, TilingLegalTM.orPair,
    TilingComparisonTM.orHeader, List.finRange_succ, List.append_assoc]

private theorem xor_bytes (a : FormulaSpliceTM.Field → List Bool) :
    FormulaSpliceTM.expand a xorPattern = TilingFormulaEncoding.xor (a .first) (a .second) := by
  have exp (p q : List FormulaSpliceTM.Piece) :
      FormulaSpliceTM.expand a (p ++ q) = FormulaSpliceTM.expand a p ++ FormulaSpliceTM.expand a q :=
    List.flatMap_append
  rw [xorPattern]
  simp only [exp, expanded_literals]
  simp [TilingFormulaEncoding.xor, both_bytes, either_bytes, TilingFormulaEncoding.neg, TilingLegalTM.negTag,
    FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, List.append_assoc]

private theorem arguments_length (wire : Nat) (mask : List FormulaWireBlockTM.Mask) :
    (FormulaWireBlockTM.arguments wire mask).length ≤ mask.length * (wire + mask.length + 7) := by
  induction mask generalizing wire with
  | nil => simp [FormulaWireBlockTM.arguments]
  | cons b mask ih =>
    have one : (FormulaWireBlockTM.atomBits wire b).length ≤ wire + 7 := by
      rcases b with _ | p
      · simp [FormulaWireBlockTM.atomBits]
      · cases p <;> simp [FormulaWireBlockTM.atomBits, unary]
    have more := ih (wire + 1)
    simp only [FormulaWireBlockTM.arguments, List.length_cons, List.length_append]
    rw [Nat.add_mul mask.length 1, Nat.one_mul, ← show wire + 1 + mask.length = wire + (mask.length + 1) by omega]
    omega

theorem result_length {w : Nat} (base : Nat) (pos : Fin w) :
    (TilingFormulaEncoding.predecessor base pos).length ≤ 100 * (base + w + 1)^2 := by
  have a := arguments_length base (FormulaWireBlockTM.borrowMask pos)
  simp only [FormulaWireBlockTM.borrowMask, List.length_ofFn] at a
  change (FormulaWireBlockTM.arguments base (FormulaWireBlockTM.borrowMask pos)).length ≤ _ at a
  have h : (FormulaWireBlockTM.borrowMask pos).length = w := by simp [FormulaWireBlockTM.borrowMask]
  simp [TilingFormulaEncoding.predecessor, TilingFormulaEncoding.xor, both_bytes, either_bytes,
    TilingFormulaEncoding.neg, TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits, FormulaWireBlockTM.formulaBits,
    h, TilingLegalTM.orPair, TilingComparisonTM.pairHeader, TilingComparisonTM.orHeader,
    TilingComparisonTM.andHeader, unary]
  have fit := pos.isLt
  nlinarith only [a, fit, Nat.zero_le (base^2), Nat.zero_le (w^2), Nat.zero_le (base * w)]

/-- The borrow bits and wire bits are generated before the XOR is assembled.
The same finite machine performs both compilations and the substitution. -/
theorem run_predecessor {w : Nat} (base : Nat) (pos : Fin w) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start base pos) (some c) (timeBound base w)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = TilingFormulaEncoding.predecessor base pos ∧
      c.stk (.atom .output) = TilingFormulaEncoding.wire (base + pos.val) := by
  let b₀ := borrowStart base pos
  let b₁ := FormulaWireBlockTM.final base (FormulaWireBlockTM.borrowMask pos)
  let a₀ := atomStart base pos.val
  let id := base + pos.val
  let a₁ := FormulaWireBlockTM.final id [some true]
  let a₂ := atomWire id
  let words := args b₁ a₂
  let output := FormulaSpliceTM.expand words xorPattern
  have borrow := (FormulaWireBlockTM.run_masked .borrow base (pos.val + 1) (List.ofFn (fun _ : Fin w => false))
    (by rw [List.length_ofFn]; exact pos.isLt)).1
  rw [List.length_ofFn, FormulaWireBlockTM.buildMask_borrow] at borrow
  have h₁ := StackPhaseLink.embed_run borrowPhase (by intro x y h; cases h; rfl) (fun _ => rfl)
    (tapes b₀ a₀) FormulaWireBlockTM.instructions instructions (fun _ => rfl) borrow
  rw [image_borrow, image_borrow] at h₁
  have h₂ := StackPhaseLink.embed_run atomPhase (by intro x y h; cases h; rfl) (fun _ => rfl)
    (tapes b₁ a₀) FormulaWireBlockTM.instructions instructions (fun _ => rfl)
    (FormulaWireBlockTM.run_block id [some true]).1
  rw [image_atom, image_atom] at h₂
  have entry : step ⟨some .afterBorrow, .inl FormulaWireBlockTM.clear, tapes b₁ a₀⟩ =
      some ⟨some (.atom .begin), .inl FormulaWireBlockTM.clear, tapes b₁ a₀⟩ := rfl
  have h₃ := StackPhaseLink.embed_run splicePhase splice_injective (fun _ => rfl)
    (tapes b₁ a₂) FormulaSpliceTM.instructions instructions (fun _ => rfl) (FormulaSpliceTM.run_splice words xorPattern).1
  unfold FormulaSpliceTM.start FormulaSpliceTM.final FormulaSpliceTM.ready at h₃
  rw [image_splice _ _ _ _ rfl, image_splice _ _ _ _ rfl] at h₃
  have load : RunsIn ⟨some .afterAtom, .inl FormulaWireBlockTM.clear, tapes b₁ a₁⟩
      ⟨some (.splice .read), .inr none, tapes b₁ a₂ { pattern := xorPattern, argument := words }⟩ 1 := by
    have h := load_splice b₁ id
    convert one h using 1
    congr 1
    funext k
    cases k with
    | splice k =>
      cases k with
      | argument f => cases f <;> rfl
      | _ => rfl
    | _ => rfl
  have done : step ⟨some .done, .inr none, tapes b₁ a₂ { argument := words, output }⟩ =
      some ⟨none, .inr none, tapes b₁ a₂ { argument := words, output }⟩ := rfl
  have run := thenRun h₁ (thenRun (one entry) (thenRun h₂ (thenRun load (thenRun h₃ (one done)))))
  have bytes : output = TilingFormulaEncoding.predecessor base pos := by
    unfold output
    rw [xor_bytes]
    rfl
  refine ⟨_, widen run ?_, rfl, bytes, rfl⟩
  have len := result_length base pos
  have fit := pos.isLt
  have iwidth : id ≤ base + w := Nat.le_of_lt (Nat.add_lt_add_left fit base)
  have pat : xorPattern.length = 28 := by decide
  change _ + (1 + (_ + (1 + (FormulaSpliceTM.timeBound words xorPattern + 1)))) ≤ _
  unfold timeBound FormulaWireBlockTM.maskedTime FormulaWireBlockTM.timeBound FormulaSpliceTM.timeBound
  change _ + (1 + (_ + (1 + (3 * (xorPattern.length + output.length) + 2 + 1)))) ≤ _
  rw [pat, bytes]
  simp only [List.length_cons, List.length_nil]
  nlinarith only [len, iwidth, Nat.zero_le (base^2), Nat.zero_le (w^2), Nat.zero_le (base * w)]

end NPOracle.GridTiling.TilingPredecessorTM
