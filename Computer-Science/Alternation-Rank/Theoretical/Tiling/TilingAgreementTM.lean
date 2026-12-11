import Theoretical.Tiling.TilingAgreementTMModel
import Theoretical.Machines.Circuits.FormulaWireBlockTM
import Theoretical.Machines.Circuits.FormulaSpliceTM

namespace NPOracle.GridTiling.TilingAgreementTM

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

private theorem image_atom (a prior : FormulaWireBlockTM.Cfg) (body : List Bool) :
    StackPhaseLink.image atomPhase (tapes prior body) a =
    ⟨some (a.l.elim .afterAtom Label.atom), .inl a.var, tapes a body⟩ := by
  have inj : Function.Injective atomPhase.slot := by intro x y h; cases h; rfl
  have h := StackPhaseLink.place_agrees atomPhase inj (tapes prior body) (tapes a body) a.stk (fun _ => rfl)
    (fun k missing => by
      cases k with
      | atom k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def args (a : FormulaWireBlockTM.Cfg) (body : List Bool) : FormulaSpliceTM.Field → List Bool
  | .first => a.stk .output
  | .second => body
  | .third => []

private theorem splice_injective : Function.Injective splicePhase.slot := by
  intro x y h
  cases x <;> cases y <;> try cases h <;> try rfl
  all_goals
    first
    | rename_i f g; cases f <;> cases g <;> cases h <;> rfl
    | rename_i f; cases f <;> cases h

private theorem image_splice (a : FormulaWireBlockTM.Cfg) (body : List Bool)
    (l : Option FormulaSpliceTM.Label) (s : FormulaSpliceTM.Tapes) (arg : s.argument = args a body) :
    StackPhaseLink.image splicePhase (tapes a body) (FormulaSpliceTM.config l s) =
    ⟨some (l.elim .done Label.splice), .inr none, tapes a body s⟩ := by
  have h := StackPhaseLink.place_agrees splicePhase splice_injective (tapes a body) (tapes a body s)
    (FormulaSpliceTM.config l s).stk (fun k => by
      cases k with
      | argument f =>
        cases f with
        | first =>
          change a.stk .output = s.argument .first
          rw [arg]
          rfl
        | second =>
          change body = s.argument .second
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

private def wireCfg (i : Nat) : FormulaWireBlockTM.Cfg :=
  FormulaWireBlockTM.config none FormulaWireBlockTM.clear
    { index := List.replicate (i + 1) (), output := TilingFormulaEncoding.wire i }

private theorem load_splice (i : Nat) (body : List Bool) :
    step ⟨some .afterAtom, .inl FormulaWireBlockTM.clear, tapes (FormulaWireBlockTM.final i [some true]) body⟩ =
      some ⟨some (.splice .read), .inr none,
        tapes (wireCfg i) body { pattern := agreementPattern, argument := args (wireCfg i) body }⟩ := by
  simp [step, instructions, TM2.step, TM2.stepAux, agreementPattern, discardHeader, loadPattern,
    TilingPredecessorTM.literalPieces, TilingLegalTM.orPair, TilingComparisonTM.pairHeader,
    TilingComparisonTM.orHeader, TilingComparisonTM.andHeader, TilingLegalTM.negTag, unary, List.replicate_succ,
    tapes, spliceTapes, FormulaWireBlockTM.final, wireCfg, FormulaWireBlockTM.formulaBits,
    FormulaWireBlockTM.arguments, FormulaWireBlockTM.config, FormulaSpliceTM.ready, FormulaSpliceTM.config,
    TilingFormulaEncoding.wire, Function.update]
  funext k
  cases k with
  | splice k => cases k with | argument f => cases f <;> rfl | _ => rfl
  | atom k => cases k <;> rfl
  | body => rfl

private theorem literal_expands (a : FormulaSpliceTM.Field → List Bool) (bits : List Bool) :
    FormulaSpliceTM.expand a (TilingPredecessorTM.literalPieces bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simpa [FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, TilingPredecessorTM.literalPieces]
      using congrArg (b :: ·) ih

private theorem agree_bytes (p q : List Bool) :
    TilingFormulaEncoding.agree p q =
      TilingLegalTM.orPair ++ TilingComparisonTM.pairHeader ++ p ++ q ++ TilingComparisonTM.pairHeader ++
        TilingLegalTM.negTag ++ p ++ TilingLegalTM.negTag ++ q := by
  simp [TilingFormulaEncoding.agree, TilingFormulaEncoding.either, TilingFormulaEncoding.both,
    TilingFormulaEncoding.all, TilingFormulaEncoding.any, TilingFormulaEncoding.neg, TilingLegalTM.negTag,
    TilingLegalTM.orPair, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    TilingComparisonTM.orHeader, List.finRange_succ, List.append_assoc]

private theorem pattern_expands (a : FormulaSpliceTM.Field → List Bool) :
    FormulaSpliceTM.expand a agreementPattern = TilingFormulaEncoding.agree (a .first) (a .second) := by
  have exp (p q : List FormulaSpliceTM.Piece) :
      FormulaSpliceTM.expand a (p ++ q) = FormulaSpliceTM.expand a p ++ FormulaSpliceTM.expand a q :=
    List.flatMap_append
  simp only [agreementPattern, exp, literal_expands, agree_bytes]
  simp [FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, List.append_assoc]

/-- From the unary slot index and its predicate body, the machine emits the
original agreement formula in linear time and preserves the predicate body. -/
theorem run_agreement (i : Nat) (body : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start i body) (some c) (timeBound i body.length)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i) body ∧
      c.stk .body = body := by
  let a₀ := FormulaWireBlockTM.start i [some true]
  let a := wireCfg i
  let output := FormulaSpliceTM.expand (args a body) agreementPattern
  have h := StackPhaseLink.embed_run atomPhase (by intro x y h; cases h; rfl) (fun _ => rfl)
    (tapes a₀ body) FormulaWireBlockTM.instructions instructions (fun _ => rfl)
    (FormulaWireBlockTM.run_block i [some true]).1
  rw [image_atom, image_atom] at h
  have s := StackPhaseLink.embed_run splicePhase splice_injective (fun _ => rfl)
    (tapes a body) FormulaSpliceTM.instructions instructions (fun _ => rfl)
    (FormulaSpliceTM.run_splice (args a body) agreementPattern).1
  unfold FormulaSpliceTM.start FormulaSpliceTM.final FormulaSpliceTM.ready at s
  rw [image_splice _ _ _ _ rfl, image_splice _ _ _ _ rfl] at s
  have done : step ⟨some .done, .inr none, tapes a body { argument := args a body, output }⟩ =
      some ⟨none, .inr none, tapes a body { argument := args a body, output }⟩ := rfl
  have all := thenRun h (thenRun (one (load_splice i body)) (thenRun s (one done)))
  have bytes : output = TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i) body :=
    pattern_expands (args a body)
  refine ⟨_, widen all ?_, rfl, bytes, rfl⟩
  unfold timeBound FormulaSpliceTM.timeBound FormulaWireBlockTM.timeBound
  change 8 * (1 + 1) * (i + 1 + 6) + (1 + (3 * (agreementPattern.length + output.length) + 2 + 1)) ≤ _
  have pat : agreementPattern.length = 28 := by decide
  rw [pat, bytes, agree_bytes]
  simp [TilingLegalTM.orPair, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    TilingComparisonTM.orHeader, TilingLegalTM.negTag, TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits, unary]
  omega

end NPOracle.GridTiling.TilingAgreementTM
