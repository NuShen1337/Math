import Theoretical.Games.GameComplexityG5Model
import Theoretical.Games.GameComplexityG2
import Theoretical.Reverse.ReverseGameR4Mix

/-! Uniform fixed-topology compilation of two-prover protocols. -/

namespace NPOracle.GameComplexity

open Polynomial ThresholdEncoding _root_.NPOracle.ActualRankEncoding SATQueryCertificate BitEmit
  TodaExistential.Timed BoundedTM2 LayeredBooleanCircuit

namespace FixedCompilation

private theorem constantFormula {α : Type} {n : Nat} (f : UnboundedFormula α) :
    ∃ T : FormulaTemplate α n, ∀ x, T.instantiate x = f := by
  induction f with
  | literal b => exact ⟨.atom (.const b), fun _ => rfl⟩
  | input i => exact ⟨.input i, fun _ => rfl⟩
  | neg _ ih =>
    obtain ⟨T, h⟩ := ih
    exact ⟨.neg T, fun x => by simp [FormulaTemplate.instantiate, h]⟩
  | all _ ih =>
    choose T h using ih
    exact ⟨.all T, fun x => by simp [FormulaTemplate.instantiate, h]⟩
  | any _ ih =>
    choose T h using ih
    exact ⟨.any T, fun x => by simp [FormulaTemplate.instantiate, h]⟩

private theorem unaryAtom {n : Nat} (a : ProjectionAtom n) (f : Bool → Bool) :
    ∃ b : ProjectionAtom n, ∀ x, b.eval x = f (a.eval x) := by
  cases a with
  | const b => exact ⟨.const (f b), fun _ => rfl⟩
  | pos i =>
    cases hf : f false <;> cases ht : f true
    · exact ⟨.const false, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩
    · exact ⟨.pos i, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩
    · exact ⟨.neg i, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩
    · exact ⟨.const true, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩
  | neg i =>
    cases hf : f false <;> cases ht : f true
    · exact ⟨.const false, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩
    · exact ⟨.neg i, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩
    · exact ⟨.pos i, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩
    · exact ⟨.const true, fun x => by cases h : x i <;> simp [ProjectionAtom.eval, h, hf, ht]⟩

attribute [local instance] Verifier.stackEnum Verifier.labelEnum Verifier.regEnum Verifier.symbolEnum
  Verifier.labelEq Verifier.regEq Verifier.symbolEq

private theorem cell {n m w : Nat} (V : Verifier) (p : List (ProjectionAtom n))
    (i : Nat) (z : Option (V.tm.Γ V.tm.k₀)) (r : Fin m → Fin w) :
    ∃ T : FormulaTemplate (Fin w) n, ∀ x, T.instantiate x =
      (V.inputCell (p.map (ProjectionAtom.eval x)) m i z).renameInputs r := by
  by_cases h : i < p.length
  · obtain ⟨a, ha⟩ := unaryAtom p[i] (fun b => decide (some (V.input.symm b) = z))
    exact ⟨.atom a, fun x => by
      simp [Verifier.inputCell, h, FormulaTemplate.instantiate, ha, UnboundedFormula.renameInputs]⟩
  · obtain ⟨T, ht⟩ := constantFormula (n := n)
      ((V.inputCell (p.map (ProjectionAtom.eval (zeroTranscript n))) m i z).renameInputs r)
    exact ⟨T, fun x => by rw [ht]; simp only [Verifier.inputCell, List.length_map, h, dite_false]⟩

private theorem layers {n m w : Nat} (ticks : Nat)
    (init : Transcript n → Fin w → UnboundedFormula (Fin m))
    (step : Fin w → UnboundedFormula (Fin w)) (out : Fin w)
    (hi : ∀ (i : Fin w) (d : Nat) (r : Fin m → Fin d),
      ∃ T : FormulaTemplate (Fin d) n, ∀ x, T.instantiate x = (init x i).renameInputs r) :
    ∃ T : CircuitTemplate m n, ∀ x, T.instantiate x = circuit ticks (init x) step out := by
  have gates : ∀ g : Fin ((ticks + 1) * w), ∃ T : FormulaTemplate (Fin (m + g.val)) n,
      ∀ x, T.instantiate x = (circuit ticks (init x) step out).gate g := by
    intro g
    obtain ⟨⟨t, i⟩, rfl⟩ := finProdFinEquiv.surjective g
    change ∃ T : FormulaTemplate (Fin (m + (gateIndex t i).val)) n,
      ∀ x, T.instantiate x = (circuit ticks (init x) step out).gate (gateIndex t i)
    simp only [circuit_gate_at]
    refine Fin.cases ?_ (fun t => ?_) t
    · simp only [formulaAt, Fin.cases_zero]
      exact hi i _ _
    · simp only [formulaAt, Fin.cases_succ]
      exact constantFormula _
  choose gates hg using gates
  refine ⟨⟨_, gates, (gateIndex (Fin.last ticks) out).natAdd m⟩, fun x => ?_⟩
  exact congrArg (fun gs => BooleanCircuit.mk ((ticks + 1) * w) gs
    ((gateIndex (Fin.last ticks) out).natAdd m)) (funext fun g => hg g x)

-- Make the capacity an explicit parameter so the type of each slot is
-- independent of the contents of the fixed prefix.
private def initialAt (V : Verifier) (m cap : Nat) (fixed : List Bool) :
    ConfigurationFormula V.tm.Γ V.tm.Λ V.tm.σ cap (Fin m) where
  label l := .literal (decide (some V.tm.main = l))
  register r := .literal (decide (V.tm.initialState = r))
  cells k i z := if h : k = V.tm.k₀ then V.inputCell fixed m i.val (h ▸ z)
    else .literal (decide (none = z))

private def clockAt (V : Verifier) (m ticks c : Nat) (fixed : List Bool) : BooleanCircuit m :=
  clockCircuit V.tm.m ticks (initialAt V m (c + 1) fixed)
    (.inr (.inr ⟨V.tm.k₁, ⟨0, Nat.succ_pos _⟩, some (V.output.symm true)⟩))

private theorem clockTemplate {n : Nat} (V : Verifier) (m ticks c : Nat)
    (p : List (ProjectionAtom n)) :
    ∃ T : CircuitTemplate m n, ∀ x,
      T.instantiate x = clockAt V m ticks c (p.map (ProjectionAtom.eval x)) := by
  unfold clockAt clockCircuit
  apply layers
  intro i d r
  generalize bitAt i = b
  rcases b with l | reg | ⟨k, j, z⟩
  · exact constantFormula _
  · exact constantFormula _
  · simp only [indexedForm, initialAt]
    by_cases hk : k = V.tm.k₀
    · simp only [hk, dite_true]
      exact cell V p j.val _ r
    · simp only [hk, dite_false]
      exact constantFormula _

noncomputable def compiled (G : Generator) (fixed : List Bool) (m : Nat) : BooleanCircuit m :=
  let F := RawSATBatch.timedGenerator G
  let V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
  V.circuit fixed m (G.clock.eval (fixed.length + m))

theorem compiled_eval (G : Generator) (fixed : List Bool) {m : Nat} (y : Transcript m)
    {b : Bool} (h : G.generate (fixed ++ List.ofFn y) = [b]) :
    (compiled G fixed m).eval y = b := by
  obtain ⟨c, run, halt, out⟩ := RankPlanCircuit.generator_realize_verifier G fixed y _ le_rfl
  rw [h, List.map_singleton] at out
  exact Verifier.circuit_eval _ fixed y _ b ⟨c, run, halt, out⟩

theorem compiled_writer (G : Generator) {A : Type} {s fixed : A → List Bool} {m : A → Nat}
    (hf : Writes s fixed) (hm : Counts s m) :
    Writes s (fun a => encodeCircuit (compiled G (fixed a) (m a))) :=
  RankPlanCircuit.verifier_encodeCircuit_writer _ hf hm ((hf.length.add hm).eval G.clock)

theorem compiled_template (G : Generator) (n m : Nat) (tail : List Bool) :
    ∃ T : CircuitTemplate m n, ∀ x,
      T.instantiate x = compiled G (frame (List.ofFn x) tail) m := by
  let p : List (ProjectionAtom n) := (unary n).map .const ++ List.ofFn ProjectionAtom.pos ++ tail.map .const
  have hp : ∀ x, frame (List.ofFn x) tail = p.map (ProjectionAtom.eval x) := by
    intro x
    simp [frame, p, List.map_ofFn, Function.comp_def, ProjectionAtom.eval]
  let F := RawSATBatch.timedGenerator G
  let V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
  let ticks := G.clock.eval (p.length + m)
  obtain ⟨T, hT⟩ := clockTemplate V m ticks (p.length + m + ticks * machinePushBound V.tm) p
  refine ⟨T, fun x => ?_⟩
  rw [hp, hT]
  let a := p.map (ProjectionAtom.eval x)
  change _ = clockAt V m (G.clock.eval (a.length + m))
    (a.length + m + G.clock.eval (a.length + m) * machinePushBound V.tm) a
  rw [show a.length = p.length from List.length_map _]

private def asReverse (g : SuccinctGame) : ReverseGame.SuccinctTwoProverGame :=
  ⟨g.r, g.q₁, g.q₂, g.a₁, g.a₂, g.question₁, g.question₂, g.accept⟩

private theorem pack_join {r a b : Nat} (t : Transcript r) (u : Transcript a) (v : Transcript b) :
    packAcceptInput t u v = ReverseGame.join3 t u v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [packAcceptInput, ReverseGame.join3]
    · simp [packAcceptInput, ReverseGame.join3, show ¬ r + k.val < r by omega]
  · simp [packAcceptInput, ReverseGame.join3, show ¬ r + a + j.val < r by omega,
      show ¬ r + a + j.val < r + a by omega]

private theorem asReverse_count (g : SuccinctGame) (M : Nat) :
    g.OptimalCount M ↔ (asReverse g).OptimalCount M := by
  have eq : g.toGame = (asReverse g).toGame := by
    simp only [SuccinctGame.toGame, asReverse, ReverseGame.SuccinctTwoProverGame.toGame, pack_join]
  unfold SuccinctGame.OptimalCount ReverseGame.SuccinctTwoProverGame.OptimalCount
  rw [eq]
  exact Iff.rfl

private theorem table_writer {A : Type} {s : A → List Bool} {q : A → Nat}
    (w : ∀ a, Fin (q a) → List Bool)
    (h : Writes s fun a => RawSATBatch.frameWords (List.ofFn (w a))) :
    Writes s fun a => ReverseGame.frameTable (List.ofFn (w a)) :=
  (Writes.splitUnary (n := q) (w := fun a => BitEmit.table (List.ofFn (w a)))
    (h.eq fun a => by rw [frameWords_eq_unary_table, List.length_ofFn])).2

-- The reverse-game evaluator expects two unframed tables. Strip just
-- the outer frames and row counts, keeping the individual circuit codes.
private theorem recode {L : List Bool → Prop} (P : MIPProtocol L) :
    ∃ G : Generator, ∀ x, G.generate (frame x [false, false]) =
      ReverseGame.encodeGame (asReverse (P.game x)) := by
  let s := fun x => frame x [false, false]
  have hx := (read_frame (s := s) (w := id) (r := fun _ => [false, false]) (Writes.input s)).1
  have hg : Writes s (fun x => encodeGame (P.game x)) :=
    (hx.map ⟨P.compile, rfl⟩).eq P.compile_eq
  let w₁ := fun x i => encodeCircuit ((P.game x).question₁ i)
  let w₂ := fun x i => encodeCircuit ((P.game x).question₂ i)
  let q₁ := fun x => RawSATBatch.frameWords (List.ofFn (w₁ x))
  let q₂ := fun x => RawSATBatch.frameWords (List.ofFn (w₂ x))
  let a := fun x => encodeCircuit (P.game x).accept
  let t₅ := fun x => frame (q₁ x) (frame (q₂ x) (a x))
  let t₄ := fun x => unary (P.game x).a₂ ++ t₅ x
  let t₃ := fun x => unary (P.game x).a₁ ++ t₄ x
  let t₂ := fun x => unary (P.game x).q₂ ++ t₃ x
  let t₁ := fun x => unary (P.game x).q₁ ++ t₂ x
  obtain ⟨hr, h₁⟩ := Writes.splitUnary (n := fun x => (P.game x).r) (w := t₁)
    (hg.eq fun x => by simp only [encodeGame, t₁, t₂, t₃, t₄, t₅, q₁, q₂, a, w₁, w₂, List.append_assoc])
  obtain ⟨hq₁, h₂⟩ := Writes.splitUnary (n := fun x => (P.game x).q₁) (w := t₂) h₁
  obtain ⟨hq₂, h₃⟩ := Writes.splitUnary (n := fun x => (P.game x).q₂) (w := t₃) h₂
  obtain ⟨ha₁, h₄⟩ := Writes.splitUnary (n := fun x => (P.game x).a₁) (w := t₄) h₃
  obtain ⟨ha₂, h₅⟩ := Writes.splitUnary (n := fun x => (P.game x).a₂) (w := t₅) h₄
  obtain ⟨hw₁, h₆⟩ := read_frame (w := q₁) (r := fun x => frame (q₂ x) (a x)) h₅
  obtain ⟨hw₂, ha⟩ := read_frame (w := q₂) (r := a) h₆
  have head := (((hr.unary.append hq₁.unary).append hq₂.unary).append ha₁.unary).append ha₂.unary
  exact ((head.append (table_writer w₁ hw₁)).append (table_writer w₂ hw₂)).append ha

private noncomputable def uniformGame (Q₁ Q₂ A : Generator) (x : List Bool) (B : Nat) :
    SuccinctGame where
  r := B
  q₁ := B
  q₂ := B
  a₁ := B
  a₂ := B
  question₁ i := compiled Q₁ (frame x (unary i.val)) B
  question₂ i := compiled Q₂ (frame x (unary i.val)) B
  accept := compiled A (frame x []) (B + B + B)

private theorem uniform_template (Q₁ Q₂ A : Generator) (n B : Nat) :
    ∃ T : GameTemplate n, ∀ x, uniformGame Q₁ Q₂ A (List.ofFn x) B = T.instantiate x := by
  choose t₁ h₁ using fun i : Fin B => compiled_template Q₁ n B (unary i.val)
  choose t₂ h₂ using fun i : Fin B => compiled_template Q₂ n B (unary i.val)
  obtain ⟨a, ha⟩ := compiled_template A n (B + B + B) []
  refine ⟨⟨B, B, B, B, B, t₁, t₂, a⟩, fun x => ?_⟩
  simp only [GameTemplate.instantiate, uniformGame, h₁, h₂, ha]

private theorem uniform_writer (Q₁ Q₂ A : Generator) (b : Polynomial Nat) :
    Writes id (fun x => encodeGame (uniformGame Q₁ Q₂ A x (b.eval x.length))) := by
  have hx := Writes.input (id : List Bool → List Bool)
  have hb := hx.length.eval b
  have hf : Writes (rowInput id (fun x => b.eval x.length))
      (fun z => frame z.1 (unary z.2.val)) := (hx.row _).pair (Counts.column id _).unary
  have hq (Q : Generator) := frameWords_writes hb
    (fun x i => encodeCircuit (compiled Q (frame x (unary i.val)) (b.eval x.length)))
    (compiled_writer Q hf (hb.row _))
  have ha := compiled_writer A (hx.pair (Writes.fixed id [])) ((hb.add hb).add hb)
  have head := (((hb.unary.append hb.unary).append hb.unary).append hb.unary).append hb.unary
  exact head.append ((hq Q₁).pair ((hq Q₂).pair ha))

private theorem digits {B : Nat} (t : Transcript B) (j : Nat) :
    (List.ofFn t)[j]?.getD false = if h : j < B then t ⟨j, h⟩ else false := by
  by_cases h : j < B <;> simp [h]

private theorem splitTape {B : Nat} (t u v : Transcript B) :
    let w := List.ofFn (packAcceptInput t u v)
    w.take B = List.ofFn t ∧ (w.drop B).take B = List.ofFn u ∧ w.drop (B + B) = List.ofFn v := by
  simp only [packAcceptInput, List.ofFn_fin_append]
  rw [List.append_assoc, ← List.drop_drop]
  simp

private theorem widths {L : List Bool → Prop} (P : MIPProtocol L) (x : List Bool) :
    let g := P.game x
    let B := P.compile.queryClock.eval x.length
    g.r ≤ B ∧ g.q₁ ≤ B ∧ g.q₂ ≤ B ∧ g.a₁ ≤ B ∧ g.a₂ ≤ B := by
  have h := generator_output_length P.compile x
  rw [P.compile_eq] at h
  simp only [encodeGame, List.length_append, unary_length] at h
  dsimp only
  omega

-- Specializing the public mixture evaluator to a zero-bit index leaves
-- one game. We keep its exact optimal count, before any rounding.
private theorem uniform_count {L : List Bool → Prop} (P : MIPProtocol L) :
    ∃ Q₁ Q₂ A : Generator, ∀ x,
      let g := P.game x
      let B := P.compile.queryClock.eval x.length
      (uniformGame Q₁ Q₂ A x B).OptimalCount (g.optimalCount * 2 ^ (B - g.r)) := by
  let b := P.compile.queryClock
  obtain ⟨G, hG⟩ := recode P
  obtain ⟨Q₁, h₁⟩ := ReverseGame.build_question_generator 0 b G false
  obtain ⟨Q₂, h₂⟩ := ReverseGame.build_question_generator 0 b G true
  obtain ⟨A, ha⟩ := ReverseGame.build_accept_generator 0 b G
  refine ⟨Q₁, Q₂, A, fun x => ?_⟩
  let g := P.game x
  let B := b.eval x.length
  obtain ⟨hr, hq₁, hq₂, ha₁, ha₂⟩ := widths P x
  have hp := ReverseGame.padGame_optimal (asReverse g) B hr hq₁ hq₂ ha₁ ha₂
  have he := (asReverse g).optCount_unique (asReverse g).optCount_spec
    ((asReverse_count g _).mp g.optimalCount_spec)
  rw [he] at hp
  refine ReverseGame.acceptedCount_equiv (ReverseGame.padGame (asReverse g) B)
    (uniformGame Q₁ Q₂ A x B).toGame (ReverseGame.finEquivTr B)
    (.refl _) (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ hp
  · intro s
    funext i
    change (compiled Q₁ (frame x (unary i.val)) B).eval (binaryTranscript B s.val) = _
    apply compiled_eval
    rw [h₁ x i.val _ (by simp [B])]
    rw [eval_zero, List.take_zero, List.nil_append, hG, ReverseGame.readGame_encode, Option.getD_some]
    simp only [List.drop_zero, Nat.not_lt_zero, ite_false, Bool.not_false,
      ite_true, Nat.sub_zero, ReverseGame.padGame, ReverseGame.finEquivTr, digits, g]
    rfl
  · intro s
    funext i
    change (compiled Q₂ (frame x (unary i.val)) B).eval (binaryTranscript B s.val) = _
    apply compiled_eval
    rw [h₂ x i.val _ (by simp [B])]
    rw [eval_zero, List.take_zero, List.nil_append, hG, ReverseGame.readGame_encode, Option.getD_some]
    simp only [List.drop_zero, Nat.not_lt_zero, ite_false, Bool.not_true,
      Bool.false_eq_true, Nat.sub_zero, ReverseGame.padGame, ReverseGame.finEquivTr, digits, g]
    rfl
  · intro s u v
    change Transcript B at u v
    let t := binaryTranscript B s.val
    change (compiled A (frame x []) (B + B + B)).eval (packAcceptInput t u v) = _
    apply compiled_eval
    rw [ha]
    obtain ⟨ht, hu, hv⟩ := splitTape t u v
    rw [eval_zero, List.take_zero, List.nil_append, hG, ReverseGame.readGame_encode, Option.getD_some]
    simp only [List.drop_zero, Nat.zero_add, ← show B = b.eval x.length from rfl,
      ht, hu, hv, digits, ReverseGame.padGame, ReverseGame.finEquivTr,
      g, t]
    rfl

end FixedCompilation

open FixedCompilation

/-- Compile any uniform protocol to a common topology at each input length.
Padding multiplies both the optimum and the number of tapes by the same power of two. -/
theorem MIPProtocol.fixedTopology {L : List Bool → Prop} (P : MIPProtocol L) :
    Nonempty (FixedTopologyMIPProtocol L) := by
  obtain ⟨Q₁, Q₂, A, hc⟩ := uniform_count P
  let b := P.compile.queryClock
  let J := fun x : List Bool => uniformGame Q₁ Q₂ A x (b.eval x.length)
  obtain ⟨G, hG⟩ := uniform_writer Q₁ Q₂ A b
  choose T hT using fun n => uniform_template Q₁ Q₂ A n (b.eval n)
  have hm : ∀ n (x : Transcript n), J (List.ofFn x) = (T n).instantiate x := by
    intro n x
    unfold J
    rw [List.length_ofFn]
    exact hT n x
  refine ⟨{ game := J, compile := G, compile_eq := hG, template := T, matchesTemplate := hm,
            polyEncoded := ?_, complete := ?_, sound := ?_ }⟩
  · intro x hx
    have h := hc x
    dsimp only at h
    rw [SuccinctGame.optimalCount_eq (P.complete x hx), ← Nat.pow_add,
      Nat.add_sub_of_le (widths P x).1] at h
    exact h
  · intro x hx M hM
    have eq : M = (P.game x).optimalCount * 2 ^ (b.eval x.length - (P.game x).r) :=
      (SuccinctGame.optimalCount_eq hM).symm.trans (SuccinctGame.optimalCount_eq (hc x))
    rw [eq, ← Nat.mul_assoc]
    have h := Nat.mul_lt_mul_of_pos_right (P.sound x hx _ (P.game x).optimalCount_spec)
      (Nat.two_pow_pos (b.eval x.length - (P.game x).r))
    rw [← Nat.pow_add, Nat.add_sub_of_le (widths P x).1] at h
    exact h
  · refine ⟨G.queryClock, fun n => ?_⟩
    rw [← hm]
    have h := generator_output_length G (List.ofFn (zeroTranscript n))
    change ∀ x, G.generate x = encodeGame (J x) at hG
    rw [hG, List.length_ofFn] at h
    exact h

theorem fixedTopology_of_feigeLovasz (h : FeigeLovaszMIP) : FixedTopologyFeigeLovaszMIP := by
  intro L hL
  obtain ⟨P⟩ := h L hL
  exact P.fixedTopology

theorem FixedTopologyFeigeLovaszMIP.forget (h : FixedTopologyFeigeLovaszMIP) :
    FeigeLovaszMIP := by
  intro L hL
  obtain ⟨P⟩ := h L hL
  exact ⟨P.toMIPProtocol⟩

end NPOracle.GameComplexity
