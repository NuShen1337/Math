import Theoretical.Tiling.TilingKeyAddressTMModel
import Theoretical.Tiling.TilingPredecessorTM
import Theoretical.Tiling.TilingEdgeTM

namespace NPOracle.GridTiling.TilingKeyAddressTM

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

private theorem edge_injective (flag : Bool) : Function.Injective (edgePhase flag).slot := by
  intro a b h
  cases h
  rfl

private theorem image_edge (flag : Bool) (e prior : TilingEdgeTM.Cfg) (p : TilingPredecessorTM.Cfg) :
    StackPhaseLink.image (edgePhase flag) (tapes prior p) e =
    ⟨some (e.l.elim (.afterEdge flag) (.edge flag)), .inr (.inl e.var), tapes e p⟩ := by
  have h := StackPhaseLink.place_agrees (edgePhase flag) (edge_injective flag) (tapes prior p) (tapes e p)
    e.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | edge k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem previous_injective (flag : Bool) : Function.Injective (previousPhase flag).slot := by
  intro a b h
  cases h
  rfl

private theorem image_previous (flag : Bool) (e : TilingEdgeTM.Cfg) (p prior : TilingPredecessorTM.Cfg) :
    StackPhaseLink.image (previousPhase flag) (tapes e prior) p =
    ⟨some (p.l.elim (.afterPrevious flag) (.previous flag)), .inl p.var, tapes e p⟩ := by
  have h := StackPhaseLink.place_agrees (previousPhase flag) (previous_injective flag) (tapes e prior) (tapes e p)
    p.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | previous k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def args (e : TilingEdgeTM.Cfg) (p : TilingPredecessorTM.Cfg) : FormulaSpliceTM.Field → List Bool
  | .first => e.stk (.legal (.inl .output))
  | .second => p.stk (.splice .output)
  | .third => p.stk (.atom .output)

private theorem splice_injective : Function.Injective splicePhase.slot := by
  intro x y h
  cases x <;> cases y <;> try cases h <;> try rfl
  all_goals
    first
    | rename_i f g; cases f <;> cases g <;> cases h <;> rfl
    | rename_i f; cases f <;> cases h

private theorem image_splice (e : TilingEdgeTM.Cfg) (p : TilingPredecessorTM.Cfg)
    (l : Option FormulaSpliceTM.Label) (s : FormulaSpliceTM.Tapes) (arg : s.argument = args e p) :
    StackPhaseLink.image splicePhase (tapes e p) (FormulaSpliceTM.config l s) =
    ⟨some (l.elim .done Label.splice), .inr (.inr none), tapes e p s⟩ := by
  have h := StackPhaseLink.place_agrees splicePhase splice_injective (tapes e p) (tapes e p s)
    (FormulaSpliceTM.config l s).stk (fun k => by
      cases k with
      | argument f =>
        cases f with
        | first =>
          change e.stk (.legal (.inl .output)) = s.argument .first
          rw [arg]
          rfl
        | second =>
          change p.stk (.splice .output) = s.argument .second
          rw [arg]
          rfl
        | third =>
          change p.stk (.atom .output) = s.argument .third
          rw [arg]
          rfl
      | _ => rfl) (fun k missing => by
      cases k with
      | splice k =>
        cases k with
        | argument _ => rfl
        | pattern => exact False.elim (missing ⟨.pattern, rfl⟩)
        | saved => exact False.elim (missing ⟨.saved, rfl⟩)
        | reversed => exact False.elim (missing ⟨.reversed, rfl⟩)
        | output => exact False.elim (missing ⟨.output, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem load_splice (flag : Bool) (r : TilingPredecessorTM.Register)
    (e : TilingEdgeTM.Cfg) (p : TilingPredecessorTM.Cfg) :
    step ⟨some (.afterPrevious flag), .inl r, tapes e p⟩ =
      some ⟨some (.splice .read), .inr (.inr none),
        tapes e p { pattern := pattern flag, argument := args e p }⟩ := by
  cases flag <;> simp [step, instructions, TM2.step, TM2.stepAux, pattern, selectedPattern,
    pushPattern, TilingPredecessorTM.literalPieces, TilingLegalTM.orPair, TilingLegalTM.negTag,
    TilingComparisonTM.pairHeader, TilingComparisonTM.orHeader, TilingComparisonTM.andHeader, unary,
    List.replicate_succ, tapes, spliceTapes, FormulaSpliceTM.ready, FormulaSpliceTM.config, Function.update] <;>
    funext k <;> cases k with
    | splice k => cases k <;> rfl
    | _ => rfl

private theorem expanded_literals (a : FormulaSpliceTM.Field → List Bool) (bits : List Bool) :
    FormulaSpliceTM.expand a (TilingPredecessorTM.literalPieces bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simpa [FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, TilingPredecessorTM.literalPieces]
      using congrArg (b :: ·) ih

private theorem both_bytes (p q : List Bool) :
    TilingFormulaEncoding.both p q = TilingComparisonTM.pairHeader ++ p ++ q := by
  simp [TilingFormulaEncoding.both, TilingFormulaEncoding.all, TilingComparisonTM.pairHeader,
    TilingComparisonTM.andHeader, List.finRange_succ, List.append_assoc]

private theorem either_bytes (p q : List Bool) :
    TilingFormulaEncoding.either p q = TilingLegalTM.orPair ++ p ++ q := by
  simp [TilingFormulaEncoding.either, TilingFormulaEncoding.any, TilingLegalTM.orPair,
    TilingComparisonTM.orHeader, List.finRange_succ, List.append_assoc]

private theorem pattern_expands (flag : Bool) (a : FormulaSpliceTM.Field → List Bool) :
    FormulaSpliceTM.expand a (pattern flag) =
      if flag then TilingFormulaEncoding.select (a .first) (a .second) (a .third) else a .third := by
  cases flag with
  | false => simp [pattern, FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand]
  | true =>
    have exp (p q : List FormulaSpliceTM.Piece) :
        FormulaSpliceTM.expand a (p ++ q) = FormulaSpliceTM.expand a p ++ FormulaSpliceTM.expand a q :=
      List.flatMap_append
    simp only [pattern, ite_true, selectedPattern, exp, expanded_literals]
    simp [TilingFormulaEncoding.select, both_bytes, either_bytes, TilingFormulaEncoding.neg, TilingLegalTM.negTag,
      FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, List.append_assoc]

def result {w : Nat} (m : Matching) (column : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) : List Bool :=
  let base := indexBase w column
  let bit := TilingFormulaEncoding.wire (base + pos.val)
  if affected m column then
    TilingFormulaEncoding.select (TilingEdgeTM.result ⟨m, true⟩ w words)
      (TilingFormulaEncoding.predecessor base pos) bit
  else bit

private theorem result_length {w : Nat} (m : Matching) (column : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w) :
    (result m column pos words).length ≤ 500 * (w + 1)^3 := by
  let base := indexBase w column
  have hb : base ≤ w := by unfold base indexBase; split <;> omega
  have pred := TilingPredecessorTM.result_length base pos
  have sq : (base + w + 1)^2 ≤ (2*w + 1)^2 := Nat.pow_le_pow_left (by omega) 2
  have pred := pred.trans (Nat.mul_le_mul_left _ sq)
  have edge := TilingEdgeTM.result_length ⟨m, true⟩ w words hlen
  have fit := pos.isLt
  unfold result
  change (if affected m column then _ else TilingFormulaEncoding.wire (base + pos.val)).length ≤ _
  split <;> simp [TilingFormulaEncoding.select, both_bytes, either_bytes, TilingFormulaEncoding.neg,
    TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits, TilingLegalTM.orPair, TilingComparisonTM.pairHeader,
    TilingComparisonTM.orHeader, TilingComparisonTM.andHeader, unary]
  all_goals nlinarith only [edge, pred, hb, fit, Nat.zero_le (w^2), Nat.zero_le (w^3)]

/-- Compile one key-address field. The incoming condition and predecessor
formula are produced on separate tapes of this same finite machine before
assembling the selector. -/
theorem run_key_address {w : Nat} (m : Matching) (column : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start m column pos words) (some c) (timeBound w)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = result m column pos words := by
  let flag := affected m column
  let base := indexBase w column
  let e : TilingEdgeTM.Edge := ⟨m, true⟩
  let e₀ := TilingEdgeTM.start e w words
  let e₁ := TilingEdgeTM.final e w words
  let p₀ := TilingPredecessorTM.start base pos
  obtain ⟨p₁, prior, halt, prev, atom⟩ := TilingPredecessorTM.run_predecessor base pos
  change TilingPredecessorTM.Cfg at p₁
  have stop : p₁.l = none := by
    obtain ⟨l, r, t⟩ := p₁
    cases l with
    | none => rfl
    | some l => cases halt
  have a := StackPhaseLink.embed_run (edgePhase flag) (edge_injective flag) (fun _ => rfl)
    (tapes e₀ p₀) TilingEdgeTM.instructions instructions (fun _ => rfl) (TilingEdgeTM.run_edge e w words hlen).1
  rw [image_edge, image_edge] at a
  have b : step ⟨some (.afterEdge flag), .inr (.inl none), tapes e₁ p₀⟩ =
      some ⟨some (.previous flag (.borrow (.collectFront .borrow))), .inl (.inl FormulaWireBlockTM.clear),
        tapes e₁ p₀⟩ := rfl
  have c := StackPhaseLink.embed_run (previousPhase flag) (previous_injective flag) (fun _ => rfl)
    (tapes e₁ p₀) TilingPredecessorTM.instructions instructions (fun _ => rfl) prior
  rw [image_previous, image_previous, stop] at c
  let output := FormulaSpliceTM.expand (args e₁ p₁) (pattern flag)
  have d := StackPhaseLink.embed_run splicePhase splice_injective (fun _ => rfl)
    (tapes e₁ p₁) FormulaSpliceTM.instructions instructions (fun _ => rfl)
    (FormulaSpliceTM.run_splice (args e₁ p₁) (pattern flag)).1
  unfold FormulaSpliceTM.start FormulaSpliceTM.final FormulaSpliceTM.ready at d
  rw [image_splice _ _ _ _ rfl, image_splice _ _ _ _ rfl] at d
  have done : step ⟨some .done, .inr (.inr none), tapes e₁ p₁ { argument := args e₁ p₁, output }⟩ =
      some ⟨none, .inr (.inr none), tapes e₁ p₁ { argument := args e₁ p₁, output }⟩ := rfl
  have run := thenRun a (thenRun (one b) (thenRun c (thenRun (one (load_splice flag p₁.var e₁ p₁))
    (thenRun d (one done)))))
  have bytes : output = result m column pos words := by
    unfold output
    rw [pattern_expands]
    change (if flag then TilingFormulaEncoding.select (TilingEdgeTM.result e w words)
      (p₁.stk (.splice .output)) (p₁.stk (.atom .output)) else p₁.stk (.atom .output)) = _
    rw [prev, atom]
    rfl
  refine ⟨_, widen run ?_, rfl, bytes⟩
  have len := result_length m column pos words hlen
  have plen : (pattern flag).length ≤ 25 := by cases flag <;> decide
  have base_le : base ≤ w := by unfold base indexBase; split <;> omega
  have sq : (base + w + 1)^2 ≤ (2*w + 1)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold timeBound TilingEdgeTM.timeBound TilingPredecessorTM.timeBound FormulaSpliceTM.timeBound
  change _ + (1 + (_ + (1 + (3 * ((pattern flag).length + output.length) + 2 + 1)))) ≤ _
  rw [bytes]
  nlinarith only [len, plen, sq, Nat.zero_le (w^2), Nat.zero_le (w^3)]

/-- The concrete bit selector agrees with the corresponding coordinate of
the key address in the original encoding. -/
theorem result_eq_key_address {w d : Nat} (T : Instance w d) (m : Matching) (column : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    result m column pos words = TilingFormulaEncoding.keyAddress T m (address column pos) := by
  have inc : TilingEdgeTM.result ⟨m, true⟩ w words = TilingFormulaEncoding.incoming T m :=
    TilingEdgeTM.result_eq_edge T ⟨m, true⟩ words hlen hs hp hone
  obtain ⟨axis, phase⟩ := m
  cases axis <;> cases column <;>
    simp [result, address, affected, indexBase, inc, TilingFormulaEncoding.keyAddress, Fin.append_left,
      -Fin.natAdd_eq_addNat]

end NPOracle.GridTiling.TilingKeyAddressTM
