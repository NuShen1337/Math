import Theoretical.Tiling.TilingLocalTestTMModel
import Theoretical.Tiling.TilingEdgeTM
import Theoretical.Machines.Circuits.FormulaSpliceTM

namespace NPOracle.GridTiling.TilingLocalTestTM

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

private theorem edge_injective (job : Job) (inc : Bool) : Function.Injective (edgePhase job inc).slot := by
  intro a b h
  cases h
  rfl

private theorem image_edge (job : Job) (inc : Bool) (source : Bool → TilingEdgeTM.Cfg) (c : TilingEdgeTM.Cfg) :
    StackPhaseLink.image (edgePhase job inc) (tapes source) c =
    ⟨some (c.l.elim (.afterEdge job inc) (.edge job inc)), .inl c.var, tapes (Function.update source inc c)⟩ := by
  have h := StackPhaseLink.place_agrees (edgePhase job inc) (edge_injective job inc) (tapes source)
    (tapes (Function.update source inc c)) c.stk
    (fun k => by simp only [edgePhase, tapes, Function.update_self]; rfl)
    (fun k missing => by
      cases k with
      | edge dir j =>
        have neq : dir ≠ inc := fun eq => missing ⟨j, by rw [eq]; rfl⟩
        simp [tapes, Function.update_of_ne neq]
      | splice _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def args (e : Bool → TilingEdgeTM.Cfg) : FormulaSpliceTM.Field → List Bool
  | .first => (e true).stk (.legal (.inl .output))
  | .second => (e false).stk (.legal (.inl .output))
  | .third => []

private theorem splice_injective : Function.Injective splicePhase.slot := by
  intro x y h
  cases x <;> cases y <;> try cases h <;> try rfl
  all_goals
    first
    | rename_i f g; cases f <;> cases g <;> cases h <;> rfl
    | rename_i f; cases f <;> cases h

private theorem image_splice (e : Bool → TilingEdgeTM.Cfg) (l : Option FormulaSpliceTM.Label)
    (s : FormulaSpliceTM.Tapes) (arg : s.argument = args e) :
    StackPhaseLink.image splicePhase (tapes e) (FormulaSpliceTM.config l s) =
    ⟨some (l.elim .done Label.splice), .inr none, tapes e s⟩ := by
  have h := StackPhaseLink.place_agrees splicePhase splice_injective (tapes e) (tapes e s)
    (FormulaSpliceTM.config l s).stk (fun k => by
      cases k with
      | argument f =>
        cases f with
        | first =>
          change (e true).stk (.legal (.inl .output)) = s.argument .first
          rw [arg]
          rfl
        | second =>
          change (e false).stk (.legal (.inl .output)) = s.argument .second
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
      | edge _ _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

local macro "load_test_step" : tactic =>
  `(tactic| simp [step, instructions, TM2.step, TM2.stepAux, Test.pattern, pushPattern, literals,
      TilingLegalTM.orPair, TilingComparisonTM.pairHeader, TilingComparisonTM.orHeader,
      TilingComparisonTM.andHeader, TilingFormulaEncoding.literal, unary, List.replicate_succ,
      tapes, spliceTapes, FormulaSpliceTM.ready, FormulaSpliceTM.config, Function.update] <;>
      funext k <;> cases k with
      | splice k => cases k with | argument f => cases f <;> rfl | _ => rfl
      | _ => rfl)

private theorem load_splice (job : Job) (e : Bool → TilingEdgeTM.Cfg) :
    step ⟨some (.afterEdge job true), .inl none, tapes e⟩ =
      some ⟨some (.splice .read), .inr none, tapes e { pattern := job.test.pattern, argument := args e }⟩ := by
  obtain ⟨m, t⟩ := job
  cases t with
  | forbidden p yes no => cases p <;> load_test_step
  | presence | literal => load_test_step

private theorem literal_expands (a : FormulaSpliceTM.Field → List Bool) (bits : List Bool) :
    FormulaSpliceTM.expand a (literals bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simpa [FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, literals] using congrArg (b :: ·) ih

private theorem both_bytes (p q : List Bool) :
    TilingFormulaEncoding.both p q = TilingComparisonTM.pairHeader ++ p ++ q := by
  simp [TilingFormulaEncoding.both, TilingFormulaEncoding.all, TilingComparisonTM.pairHeader,
    TilingComparisonTM.andHeader, List.finRange_succ, List.append_assoc]

private theorem either_bytes (p q : List Bool) :
    TilingFormulaEncoding.either p q = TilingLegalTM.orPair ++ p ++ q := by
  simp [TilingFormulaEncoding.either, TilingFormulaEncoding.any, TilingLegalTM.orPair,
    TilingComparisonTM.orHeader, List.finRange_succ, List.append_assoc]

def result (job : Job) (w : Nat) (words : TilingLegalTM.Bound → List Bool) : List Bool :=
  job.test.result (TilingEdgeTM.result ⟨job.matching, true⟩ w words) (TilingEdgeTM.result ⟨job.matching, false⟩ w words)

private theorem pattern_expands (t : Test) (a : FormulaSpliceTM.Field → List Bool) :
    FormulaSpliceTM.expand a t.pattern = t.result (a .first) (a .second) := by
  have exp (p q : List FormulaSpliceTM.Piece) :
      FormulaSpliceTM.expand a (p ++ q) = FormulaSpliceTM.expand a p ++ FormulaSpliceTM.expand a q :=
    List.flatMap_append
  cases t with
  | presence =>
    simp only [Test.pattern, Test.result, exp, literal_expands, either_bytes]
    simp [FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, List.append_assoc]
  | literal b => exact literal_expands a _
  | forbidden p yes no =>
    cases p with
    | true => exact literal_expands a _
    | false =>
      simp only [Test.pattern, Test.result, exp, literal_expands, either_bytes, both_bytes]
      simp [FormulaSpliceTM.expand, FormulaSpliceTM.Piece.expand, List.append_assoc]

private theorem result_length (job : Job) (w : Nat) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) : (result job w words).length ≤ 500 * (w+1)^3 := by
  obtain ⟨m, t⟩ := job
  have i := TilingEdgeTM.result_length ⟨m, true⟩ w words hlen
  have o := TilingEdgeTM.result_length ⟨m, false⟩ w words hlen
  have ht : ∀ x y, (t.result x y).length ≤ 30 + x.length + y.length := by
    intro x y
    cases t with
    | forbidden b v u =>
      cases b <;> simp [Test.result, both_bytes, either_bytes, TilingFormulaEncoding.literal,
        TilingLegalTM.orPair, TilingComparisonTM.pairHeader, TilingComparisonTM.orHeader,
        TilingComparisonTM.andHeader, unary] <;> omega
    | presence =>
      simp [Test.result, either_bytes, TilingLegalTM.orPair, TilingComparisonTM.orHeader, unary]
      omega
    | literal b => simp [Test.result, TilingFormulaEncoding.literal]; omega
  have all := ht (TilingEdgeTM.result ⟨m, true⟩ w words) (TilingEdgeTM.result ⟨m, false⟩ w words)
  unfold result
  nlinarith only [i, o, all, Nat.zero_le (w^2), Nat.zero_le (w^3)]

/-- Compile the matching-presence bit or one tile compatibility test,
including the two edge predicates, on a single finite machine. -/
theorem run_test (job : Job) (w : Nat) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start job w words) (some c) (timeBound w)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = result job w words := by
  let e₀ := incomingStart job w words
  let endEdge (inc : Bool) := TilingEdgeTM.final ⟨job.matching, inc⟩ w words
  let e₁ := Function.update e₀ false (endEdge false)
  let e₂ := Function.update e₁ true (endEdge true)
  have a := StackPhaseLink.embed_run (edgePhase job false) (edge_injective job false) (fun _ => rfl)
    (tapes e₀) TilingEdgeTM.instructions instructions (fun _ => rfl)
    (TilingEdgeTM.run_edge ⟨job.matching, false⟩ w words hlen).1
  rw [image_edge, image_edge] at a
  change RunsIn ⟨some (.edge job false (.head ⟨job.matching, false⟩)), .inl none,
    tapes (Function.update e₀ false (e₀ false))⟩ ⟨some (.afterEdge job false), .inl none, tapes e₁⟩ _ at a
  rw [Function.update_eq_self] at a
  have b : step ⟨some (.afterEdge job false), .inl none, tapes e₁⟩ =
      some ⟨some (.edge job true (.head ⟨job.matching, true⟩)), .inl none, tapes e₁⟩ := rfl
  have c := StackPhaseLink.embed_run (edgePhase job true) (edge_injective job true) (fun _ => rfl)
    (tapes e₁) TilingEdgeTM.instructions instructions (fun _ => rfl)
    (TilingEdgeTM.run_edge ⟨job.matching, true⟩ w words hlen).1
  rw [image_edge, image_edge] at c
  change RunsIn ⟨some (.edge job true (.head ⟨job.matching, true⟩)), .inl none,
    tapes (Function.update e₁ true (e₁ true))⟩ ⟨some (.afterEdge job true), .inl none, tapes e₂⟩ _ at c
  rw [Function.update_eq_self] at c
  let output := FormulaSpliceTM.expand (args e₂) job.test.pattern
  have d := StackPhaseLink.embed_run splicePhase splice_injective (fun _ => rfl)
    (tapes e₂) FormulaSpliceTM.instructions instructions (fun _ => rfl)
    (FormulaSpliceTM.run_splice (args e₂) job.test.pattern).1
  unfold FormulaSpliceTM.start FormulaSpliceTM.final FormulaSpliceTM.ready at d
  rw [image_splice _ _ _ rfl, image_splice _ _ _ rfl] at d
  have done : step ⟨some .done, .inr none, tapes e₂ { argument := args e₂, output }⟩ =
      some ⟨none, .inr none, tapes e₂ { argument := args e₂, output }⟩ := rfl
  have run := thenRun a (thenRun (one b) (thenRun c (thenRun (one (load_splice job e₂)) (thenRun d (one done)))))
  have bytes : output = result job w words := by
    unfold output
    rw [pattern_expands]
    rfl
  refine ⟨_, widen run ?_, rfl, bytes⟩
  have len := result_length job w words hlen
  have p : job.test.pattern.length ≤ 30 := by
    cases job.test with
    | forbidden b v u => cases b <;> decide +revert
    | presence | literal => decide +revert
  unfold timeBound TilingEdgeTM.timeBound FormulaSpliceTM.timeBound
  change _ + (1 + (_ + (1 + (3 * (job.test.pattern.length + output.length) + 2 + 1)))) ≤ _
  rw [bytes]
  nlinarith only [len, p, Nat.zero_le (w^2), Nat.zero_le (w^3)]

theorem result_eq_presence {w d : Nat} (T : Instance w d) (m : Matching)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    result ⟨m, .presence⟩ w words = TilingFormulaEncoding.feature T (.inr (m, .inl ())) := by
  have i := TilingEdgeTM.result_eq_edge T ⟨m, true⟩ words hlen hs hp hone
  have o := TilingEdgeTM.result_eq_edge T ⟨m, false⟩ words hlen hs hp hone
  change TilingFormulaEncoding.either (TilingEdgeTM.result ⟨m, true⟩ w words)
    (TilingEdgeTM.result ⟨m, false⟩ w words) = _
  rw [i, o]
  rfl

theorem result_eq_check {w d : Nat} (T : Instance w d) (tile : Fin d) (k : Check d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    result (checkJob T tile k) w words = TilingFormulaEncoding.check T tile k := by
  cases k with
  | inl a => rfl
  | inr pair =>
    obtain ⟨m, a, b⟩ := pair
    have i := TilingEdgeTM.result_eq_edge T ⟨m, true⟩ words hlen hs hp hone
    have o := TilingEdgeTM.result_eq_edge T ⟨m, false⟩ words hlen hs hp hone
    have hi : TilingEdgeTM.result ⟨m, true⟩ w words = TilingFormulaEncoding.incoming T m := i
    have ho : TilingEdgeTM.result ⟨m, false⟩ w words = TilingFormulaEncoding.outgoing T m := o
    simp only [result, checkJob, hi, ho, TilingFormulaEncoding.check]
    cases permitted T m.1 a b <;> rfl

end NPOracle.GridTiling.TilingLocalTestTM
