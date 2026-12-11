import Theoretical.Quantum.QuantumTranslate
import Theoretical.Witness.RelativePolynomial
import Theoretical.Witness.RelativeM7

open scoped BigOperators

namespace NPOracle.OracleDiagonal.QuantumTranslate

open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile
open QuantumOracleCircuit UniformQuantumCircuit Relative Relative.Coherent QuantumReplace

section ForwardRelativeToUniform

private theorem readOrder_iff_all_lt {n : Nat} : ∀ (sw : WireCode),
    (readOrder n sw).isSome = sw.all fun p => decide (p.1 < n ∧ p.2 < n)
  | [] => rfl
  | (a, b) :: rest => by
    simp only [readOrder, List.all_cons]
    by_cases hab : a < n ∧ b < n
    · simp only [hab]
      have ih := readOrder_iff_all_lt (n := n) rest
      cases hr : readOrder n rest <;> simp [hr] at ih ⊢ <;> exact ih
    · simp [hab]

private theorem mapM_filterMap_read {α β : Type} (f : α → Option β) (g : Nat → Option α)
    (h : Nat → Option β)
    (hstep : ∀ k, (g k).bind f = h k ∧ (∀ a, g k = some a → (f a).isSome)) :
    ∀ (ks : List Nat), (ks.filterMap g).mapM f = some (ks.filterMap h)
  | [] => rfl
  | k :: rest => by
    simp only [List.filterMap_cons]
    obtain ⟨hb, hs⟩ := hstep k
    cases hgk : g k with
    | none =>
      rw [hgk] at hb; simp only [Option.bind_none] at hb
      rw [← hb]; exact mapM_filterMap_read f g h hstep rest
    | some a =>
      rw [hgk] at hb; simp only [Option.bind_some] at hb
      rw [← hb]
      cases hfa : f a with
      | none => have := hs a hgk; simp [hfa] at this
      | some b =>
        simp only [List.mapM_cons, hfa, mapM_filterMap_read f g h hstep rest]; rfl

/-- Exact syntactic parsing of `generatorCircuitCode M arityOf q` recovers `M.circuit (1^q) lib`
for any `arityOf` agreeing with `(Encodable.decode ·).map lib.arity`. -/
theorem readCircuit_generatorCircuitCode {G : Type} [Encodable G] (lib : Library G)
    (M : Relative.Coherent.Generator) (arityOf : Nat → Option Nat)
    (harity : ∀ k, arityOf k = (Encodable.decode k : Option G).map lib.arity) (q : Nat) :
    readCircuit (V := Unit) lib (generatorCircuitCode M arityOf q) =
      some ⟨(M.initial (List.replicate q true)).length,
        M.circuit (List.replicate q true) lib⟩ := by
  let w := List.replicate q true
  let init := M.initial w
  let n := init.length
  have hgates : ∀ i,
      (generatorGateCodes M w arityOf n i).mapM (readGate lib n) = some (M.gates w lib n i) := by
    intro i; unfold generatorGateCodes Generator.gates; apply mapM_filterMap_read
    intro j; dsimp only
    let data := M.record w i (j + 1) 0
    by_cases hen : Generator.enabled (M.record w i (j + 1) 0)
    · simp only [hen, ite_true]
      let sym := M.field w (M.record w i (j + 1) 0) 1
      let sw := M.swaps w i (j + 1)
      have hro := readOrder_iff_all_lt (n := n) sw
      have hbody : ∀ (ok : Bool),
          ok = (readGate lib n (sym, sw)).isSome →
          (if ok = true then some (sym, sw) else none).bind (readGate lib n) = readGate lib n (sym, sw) ∧
          ∀ a, (if ok = true then some (sym, sw) else none) = some a → (readGate lib n a).isSome = true := by
        intro ok hok; cases ok
        · simp only [Bool.false_eq_true, ite_false, Option.bind_none, reduceCtorEq, false_implies,
            implies_true, and_true]
          cases hr : readGate lib n (sym, sw) <;> simp_all
        · exact ⟨rfl, fun _ ha => by cases ha; exact hok.symm⟩
      apply hbody
      rw [harity sym, ← hro, readGate]
      cases hdec : (Encodable.decode sym : Option G) with
      | none => rfl
      | some g =>
        cases hord : readOrder n sw with
        | none => simp
        | some ord => by_cases hf : lib.arity g ≤ n <;> simp [hf]
    · rw [ite_eq_right hen, ite_eq_right hen]; simp
  have hblocks : ((List.range (M.size w)).filterMap fun i =>
        generatorBatchCode M w arityOf n (i + 1)).mapM (readBatch (V := Unit) lib n) =
      some ((List.range (M.size w)).filterMap fun i => M.block w lib n (i + 1)) := by
    apply mapM_filterMap_read
    intro i
    dsimp only [generatorBatchCode, Generator.block]
    by_cases hf : Generator.enabled (M.record w (i + 1) 0 0) = true ∧
        M.field w (M.record w (i + 1) 0 0) 1 * M.field w (M.record w (i + 1) 0 0) 2 +
          M.field w (M.record w (i + 1) 0 0) 1 ≤ n
    · have hro := readOrder_iff_all_lt (n := n) (M.swaps w (i + 1) 0)
      cases hord : readOrder n (M.swaps w (i + 1) 0) with
      | none =>
        have hall : ((M.swaps w (i + 1) 0).all fun p => decide (p.1 < n ∧ p.2 < n)) = false := by
          rw [← hro, hord]; rfl
        simp only [hf.1, hf.2, decide_true, hall, Bool.and_true, Bool.and_false, Bool.false_eq_true,
          ite_false, Option.bind_none, and_self, dite_true, bind, reduceCtorEq, false_implies,
          implies_true]
      | some ord =>
        have hall : ((M.swaps w (i + 1) 0).all fun p => decide (p.1 < n ∧ p.2 < n)) = true := by
          rw [← hro, hord]; rfl
        have hrb : readBatch (V := Unit) lib n
            (M.field w (M.record w (i + 1) 0 0) 1, M.field w (M.record w (i + 1) 0 0) 2,
              M.swaps w (i + 1) 0,
              if (Relative.read (M.record w (i + 1) 0 0) 3).headD false then some 0 else none,
              generatorGateCodes M w arityOf n (i + 1)) =
            some ⟨⟨M.field w (M.record w (i + 1) 0 0) 1, M.field w (M.record w (i + 1) 0 0) 2,
                hf.2, ord⟩,
              if (Relative.read (M.record w (i + 1) 0 0) 3).headD false then .verifier () else .direct,
              M.gates w lib n (i + 1)⟩ := by
          have hk : readKind (V := Unit)
              (if (Relative.read (M.record w (i + 1) 0 0) 3).headD false then some 0 else none) =
              some (if (Relative.read (M.record w (i + 1) 0 0) 3).headD false then .verifier () else .direct) := by
            cases (Relative.read (M.record w (i + 1) 0 0) 3).headD false <;> rfl
          simp only [readBatch, hf.2, dite_true, hord, hk, hgates (i + 1), bind, Option.bind_some, pure]
        simp only [hf.1, hf.2, decide_true, hall, Bool.and_self, ite_true, and_self, dite_true,
          Option.bind_some, hrb, Option.some.injEq, forall_eq', Option.isSome_some, bind, pure]
    · have hfalse : (Generator.enabled (M.record w (i + 1) 0 0) &&
          decide (M.field w (M.record w (i + 1) 0 0) 1 * M.field w (M.record w (i + 1) 0 0) 2 +
            M.field w (M.record w (i + 1) 0 0) 1 ≤ n) &&
          (M.swaps w (i + 1) 0).all fun p => decide (p.1 < n ∧ p.2 < n)) = false := by
        cases he : Generator.enabled (M.record w (i + 1) 0 0) with
        | false => rfl
        | true =>
          have : ¬ M.field w (M.record w (i + 1) 0 0) 1 * M.field w (M.record w (i + 1) 0 0) 2 +
              M.field w (M.record w (i + 1) 0 0) 1 ≤ n := fun h => hf ⟨he, h⟩
          simp [this]
      simp only [hfalse, Bool.false_eq_true, ite_false, Option.bind_none, hf, dite_false,
        reduceCtorEq, false_implies, implies_true, and_self]
  let out := M.field w (M.record w 0 0 0) 1
  have hout : readOutput n (if out < n then some out else none) =
      some (if h : out < n then some ⟨out, h⟩ else none) := by
    by_cases h : out < n <;> simp [readOutput, h]
  dsimp only [out, n, init, w] at hgates hblocks hout
  simp only [generatorCircuitCode, readCircuit, Generator.circuit, dite_true,
    hgates 0, hblocks, hout, bind, Option.bind_some, pure]
  rfl

-- Primrec / Computable helpers for executing a fixed register-machine program `P : Relative.Code`.
private theorem primrec_list_getD {α : Type} [Primcodable α] (d : α) :
    Primrec (fun p : List α × Nat => p.1[p.2]?.getD d) :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const d) Primrec.snd.to₂).of_eq fun ⟨xs, i⟩ => by cases xs[i]? <;> rfl

private theorem primrec_list_tail {α : Type} [Primcodable α] :
    Primrec (List.tail : List α → List α) :=
  Primrec.list_tail

private theorem primrec_list_replicate {α : Type} [Primcodable α] (a : α) :
    Primrec (fun n : Nat => List.replicate n a) :=
  (Primrec.nat_iterate Primrec.id (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [id]
      rw [show (fun b : List α => a :: (n + 1, b).2) = (a :: ·) from rfl,
        Function.iterate_succ_apply', List.replicate_succ]
      exact congrArg (a :: ·) ih

private theorem primrec_list_filterMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → Option γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).filterMap (g a)) := by
  have hmap : Primrec (fun a => ((f a).map fun b =>
      Option.casesOn (motive := fun _ => List γ) (g a b) ([] : List γ) (fun c => [c])).flatten) :=
    Primrec.list_flatten.comp (Primrec.list_map hf
      (Primrec.option_casesOn hg (Primrec.const [])
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂).to₂)
  refine hmap.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.filterMap_cons]
    cases g a b <;> simp [ih]

private theorem primrec_list_take {α : Type} [Primcodable α] :
    Primrec (fun p : Nat × List α => p.2.take p.1) := by
  let gp : Primrec (fun p : Nat × List α => p) := Primrec.id
  have h := primrec_list_filterMap (Primrec.list_range.comp (Primrec.fst.comp gp))
    (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun ⟨n, xs⟩ => ?_
  have hgen : ∀ (k : Nat) (ys : List α), (List.range k).filterMap (fun i => ys[i]?) = ys.take k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro ys; cases ys with
      | nil => simp
      | cons y rest =>
        rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
        simpa [Function.comp_def] using ih rest
  exact hgen n xs

private theorem primrec_arg_eval (arg : Relative.Arg) :
    Primrec (fun xs : Bank => arg.eval xs []) := by
  cases arg with
  | reg i => exact (primrec_list_getD []).comp (Primrec.id.pair (Primrec.const i))
  | lit w => exact Primrec.const w
  | tail i => exact primrec_list_tail.comp ((primrec_list_getD []).comp (Primrec.id.pair (Primrec.const i)))
  | ones i =>
    exact (primrec_list_replicate true).comp
      (Primrec.list_length.comp ((primrec_list_getD []).comp (Primrec.id.pair (Primrec.const i))))
  | reply => exact Primrec.const []

private theorem primrec_value (e : Relative.Expr) :
    Primrec (fun xs : Bank => Relative.value xs [] e) := by
  induction e with
  | nil => exact Primrec.const []
  | cons a rest ih => exact Primrec.list_append.comp (primrec_arg_eval a) ih

private theorem primrec_jump_enter (j : Relative.Jump) :
    Primrec (fun p : Nat × Bank => let st := j.enter p.1 p.2 []; (st.pc, st.regs)) := by
  have hargs : ∀ (es : List Relative.Expr),
      Primrec (fun p : Nat × Bank => es.map fun e => (Relative.value p.2 [] e).take p.1) := by
    intro es; induction es with
    | nil => exact Primrec.const []
    | cons e rest ih =>
      exact Primrec.list_cons.comp
        (primrec_list_take.comp (Primrec.fst.pair ((primrec_value e).comp Primrec.snd))) ih
  exact (Primrec.const j.pc).pair (hargs j.args)

/-- One step of `execute P s`, returning `(none, out)` on halt and `(some (pc', regs'), [])` otherwise. -/
private def execStepOpt (ins : Relative.Instr) (s : Nat) (regs : Bank) : Option (Nat × Bank) × Bank :=
  match ins with
  | .halt _ => (none, regs)
  | .go j => let st := j.enter s regs []; (some (st.pc, st.regs), [])
  | .empty i y n => (some (if (Relative.read regs i).isEmpty then y else n, regs), [])
  | .branch e y n => (some (if (Relative.value regs [] e).headD false then y else n, regs), [])
  | _ => (none, [])

private theorem primrec_execStepOpt_instr (ins : Relative.Instr) :
    Primrec (fun p : Nat × Bank => execStepOpt ins p.1 p.2) := by
  cases ins with
  | halt _ => exact (Primrec.const none).pair Primrec.snd
  | go j => exact (Primrec.option_some.comp (primrec_jump_enter j)).pair (Primrec.const [])
  | empty i y n =>
    have his : PrimrecPred (fun p : Nat × Bank => (Relative.read p.2 i).length = 0) :=
      Primrec.eq.comp (Primrec.list_length.comp ((primrec_list_getD []).comp
        (Primrec.snd.pair (Primrec.const i)))) (Primrec.const 0)
    have hpc : Primrec (fun p : Nat × Bank => if (Relative.read p.2 i).isEmpty = true then y else n) :=
      (Primrec.ite his (Primrec.const y) (Primrec.const n)).of_eq fun p => by
        cases hr : Relative.read p.2 i <;> simp
    exact (Primrec.option_some.comp (hpc.pair Primrec.snd)).pair (Primrec.const [])
  | branch e y n =>
    have hhd : Primrec (fun w : Word => w.headD false) :=
      (Primrec.list_casesOn Primrec.id (Primrec.const false) (Primrec.fst.comp Primrec.snd).to₂).of_eq
        fun w => by cases w <;> rfl
    have hp : PrimrecPred (fun p : Nat × Bank => (Relative.value p.2 [] e).headD false = true) :=
      Primrec.eq.comp (hhd.comp ((primrec_value e).comp Primrec.snd)) (Primrec.const true)
    exact (Primrec.option_some.comp ((Primrec.ite hp (Primrec.const y) (Primrec.const n)).pair Primrec.snd)).pair
      (Primrec.const [])
  | _ => exact Primrec.const (none, [])

private theorem primrec_execFetch (P : Relative.Code) :
    Primrec (fun p : Nat × Nat × Bank => execStepOpt (Relative.fetch P ⟨p.2.1, p.2.2⟩) p.1 p.2.2) := by
  induction P with
  | nil => exact ((Primrec.const none).pair (Primrec.snd.comp Primrec.snd)).of_eq fun ⟨_, _, _⟩ => rfl
  | cons ins rest ih =>
    let gp : Primrec (fun p : Nat × Nat × Bank => p) := Primrec.id
    have h0 := (primrec_execStepOpt_instr ins).comp ((Primrec.fst.comp gp).pair (Primrec.snd.comp (Primrec.snd.comp gp)))
    have hs := ih.comp ((Primrec.fst.comp gp).pair ((Primrec.pred.comp (Primrec.fst.comp (Primrec.snd.comp gp))).pair
      (Primrec.snd.comp (Primrec.snd.comp gp))))
    exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp gp)) (Primrec.const 0)) h0 hs).of_eq
      fun ⟨s, pc, regs⟩ => by cases pc <;> rfl

private theorem primrec_execute (P : Relative.Code) :
    Primrec (fun p : Nat × Nat × Bank => Relative.Coherent.execute P p.1 p.2.1 ⟨0, p.2.2⟩) := by
  let stepFn (s : Nat) (st : Option (Nat × Bank) × Bank) : Option (Nat × Bank) × Bank :=
    match st.1 with
    | none => (none, st.2)
    | some (pc, regs) => execStepOpt (Relative.fetch P ⟨pc, regs⟩) s regs
  have hstep : Primrec (fun p : Nat × (Option (Nat × Bank) × Bank) => stepFn p.1 p.2) :=
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      ((Primrec.const none).pair (Primrec.snd.comp Primrec.snd))
      ((primrec_execFetch P).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq
      fun ⟨s, opt, out⟩ => by rcases opt with _ | ⟨pc, regs⟩ <;> rfl
  have hiter : Primrec (fun p : Nat × Nat × Bank =>
      Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank)
        (some (0, p.2.2), []) (fun _ acc => stepFn p.1 acc) p.2.1) :=
    (Primrec.nat_rec
      ((Primrec.option_some.comp ((Primrec.const 0).pair (Primrec.snd.comp Primrec.snd))).pair (Primrec.const []))
      (hstep.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))).to₂).comp
      Primrec.id (Primrec.fst.comp Primrec.snd)
  have hshift : ∀ (s n : Nat) (init : Option (Nat × Bank) × Bank),
      Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank) init (fun _ acc => stepFn s acc) (n + 1) =
      Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank) (stepFn s init) (fun _ acc => stepFn s acc) n := by
    intro s n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro init; exact congrArg (stepFn s) (ih init)
  have hnone : ∀ (s n : Nat) (out : Bank),
      Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank) (none, out) (fun _ acc => stepFn s acc) n =
        (none, out) := by
    intro s n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro out; change stepFn s _ = _; rw [ih]
  have hspec : ∀ (s t pc : Nat) (regs : Bank),
      Option.casesOn (motive := fun _ => Bank)
        (Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank)
          (some (pc, regs), []) (fun _ acc => stepFn s acc) t).1
        (Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank)
          (some (pc, regs), []) (fun _ acc => stepFn s acc) t).2
        (fun _ => []) = Relative.Coherent.execute P s t ⟨pc, regs⟩ := by
    intro s t; induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro pc regs
      rw [hshift s t (some (pc, regs), [])]
      change Option.casesOn (motive := fun _ => Bank)
        (Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank)
          (execStepOpt (Relative.fetch P ⟨pc, regs⟩) s regs) (fun _ acc => stepFn s acc) t).1
        (Nat.rec (motive := fun _ => Option (Nat × Bank) × Bank)
          (execStepOpt (Relative.fetch P ⟨pc, regs⟩) s regs) (fun _ acc => stepFn s acc) t).2
        (fun _ => []) = _
      rw [Relative.Coherent.execute]
      cases Relative.fetch P ⟨pc, regs⟩ with
      | halt _ => simp only [execStepOpt, hnone]
      | go j => exact ih (j.enter s regs []).pc (j.enter s regs []).regs
      | empty i y n => exact ih _ regs
      | branch e y n => exact ih _ regs
      | test _ _ _ => simp only [execStepOpt, hnone]
      | guess _ _ => simp only [execStepOpt, hnone]
      | queue _ _ => simp only [execStepOpt, hnone]
      | submit _ => simp only [execStepOpt, hnone]
  exact (Primrec.option_casesOn (Primrec.fst.comp hiter)
    (Primrec.snd.comp hiter) (Primrec.const []).to₂).of_eq fun ⟨s, t, regs⟩ => hspec s t 0 regs

private theorem computable_list_filterMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → Option γ} (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a => (f a).filterMap (g a)) := by
  have hmap := Primrec.list_flatten.to_comp.comp (computable_list_map hf
    (Computable.option_casesOn hg (Computable.const [])
      (Primrec.list_cons.to_comp.comp Computable.snd (Computable.const [])).to₂).to₂)
  refine hmap.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.filterMap_cons]
    cases g a b <;> simp [ih]

private theorem computable_nat_le_dec : Primrec (fun p : Nat × Nat => decide (p.1 ≤ p.2)) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)).of_eq
    fun ⟨a, b⟩ => by by_cases h : a ≤ b <;> simp [h]

private theorem computable_bool_cond {α β : Type} [Primcodable α] [Primcodable β]
    {c : α → Bool} {t e : α → β} (hc : Computable c) (ht : Computable t) (he : Computable e) :
    Computable (fun a => if c a = true then t a else e a) :=
  Computable.cond hc ht he |>.of_eq fun a => by cases c a <;> rfl

private theorem primrec_pow_const : ∀ k : Nat, Primrec (fun x : Nat => x ^ k)
  | 0 => Primrec.const 1
  | k + 1 => (Primrec.nat_mul.comp (primrec_pow_const k) Primrec.id).of_eq fun x => (pow_succ x k).symm

set_option maxHeartbeats 400000 in
/-- `generatorCircuitCode M arityOf` is computable whenever `arityOf` is computable. -/
theorem computable_generatorCircuitCode (M : Relative.Coherent.Generator)
    (arityOf : Nat → Option Nat) (ha : Computable arityOf) :
    Computable (generatorCircuitCode M arityOf) := by
  have hw : Primrec (fun q : Nat => List.replicate q true) := primrec_list_replicate true
  have hsize : Primrec (fun q : Nat => M.size (List.replicate q true)) :=
    ((primrec_pow_const M.degree).comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))).of_eq
      fun q => by simp [Generator.size]
  have hrec : Primrec (fun p : Nat × Nat × Nat × Nat =>
      M.record (List.replicate p.1 true) p.2.1 p.2.2.1 p.2.2.2) := by
    let gp : Primrec (fun p : Nat × Nat × Nat × Nat => p) := Primrec.id
    let s := hsize.comp (Primrec.fst.comp gp)
    have hcond : PrimrecPred (fun p : Nat × Nat × Nat × Nat =>
        p.2.1 ≤ M.size (List.replicate p.1 true) ∧
        p.2.2.1 ≤ M.size (List.replicate p.1 true) ∧
        p.2.2.2 ≤ M.size (List.replicate p.1 true)) :=
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) s).and
        ((Primrec.nat_le.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) s).and
          (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) s))
    have hbank : Primrec (fun p : Nat × Nat × Nat × Nat =>
        [List.replicate p.1 true, List.replicate p.2.1 true,
          List.replicate p.2.2.1 true, List.replicate p.2.2.2 true]) :=
      Primrec.list_cons.comp (hw.comp Primrec.fst)
        (Primrec.list_cons.comp (hw.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.list_cons.comp (hw.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.list_cons.comp (hw.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
              (Primrec.const []))))
    exact (Primrec.ite hcond ((primrec_execute M.program).comp (s.pair (s.pair hbank)))
      (Primrec.const [])).of_eq fun ⟨q, i, j, k⟩ => by simp [Generator.record, Generator.table]
  have hhd : Primrec (fun w : Word => w.headD false) :=
    (Primrec.list_casesOn Primrec.id (Primrec.const false) (Primrec.fst.comp Primrec.snd).to₂).of_eq
      fun w => by cases w <;> rfl
  have hen : Primrec (fun xs : Bank => Generator.enabled xs) :=
    hhd.comp ((primrec_list_getD []).comp (Primrec.id.pair (Primrec.const 0)))
  have hmin : Primrec (fun p : Nat × Nat => min p.1 p.2) := Primrec.nat_min
  have hfield : Primrec (fun p : Nat × Bank × Nat =>
      M.field (List.replicate p.1 true) p.2.1 p.2.2) :=
    hmin.comp (Primrec.pair (Primrec.list_length.comp ((primrec_list_getD []).comp Primrec.snd))
      (hsize.comp Primrec.fst))
  have hinit : Primrec (fun q : Nat => M.initial (List.replicate q true)) :=
    primrec_list_take.comp (hsize.pair
      ((primrec_list_getD []).comp
        ((hrec.comp (Primrec.id.pair (Primrec.const (0, 0, 0)))).pair (Primrec.const 0))))
  have hswaps : Primrec (fun p : Nat × Nat × Nat => M.swaps (List.replicate p.1 true) p.2.1 p.2.2) := by
    refine primrec_list_filterMap (Primrec.list_range.comp (hsize.comp Primrec.fst)) ?_
    let data := hrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.succ.comp Primrec.snd))))
    have f1 := hfield.comp ((Primrec.fst.comp Primrec.fst).pair (data.pair (Primrec.const 1)))
    have f2 := hfield.comp ((Primrec.fst.comp Primrec.fst).pair (data.pair (Primrec.const 2)))
    exact (Primrec.ite (Primrec.eq.comp (hen.comp data) (Primrec.const true))
      (Primrec.option_some.comp (f1.pair f2)) (Primrec.const none)).to₂
  have hokSw : Primrec (fun p : Nat × WireCode => p.2.all fun e => decide (e.1 < p.1 ∧ e.2 < p.1)) := by
    have hlt : PrimrecPred (fun p : Nat × (Nat × Nat) => p.2.1 < p.1 ∧ p.2.2 < p.1) :=
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).and
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
    have hstep : Primrec (fun p : Nat × (Bool × (Nat × Nat)) =>
        p.2.1 && decide (p.2.2.1 < p.1 ∧ p.2.2.2 < p.1)) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.ite (hlt.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
          (Primrec.const true) (Primrec.const false))
        (Primrec.const false)).of_eq fun ⟨n, b, a, c⟩ => by cases b <;> by_cases h : a < n ∧ c < n <;> simp [h]
    let gp : Primrec (fun p : (Nat × WireCode) × (Bool × (Nat × Nat)) => p) := Primrec.id
    refine (Primrec.list_foldl Primrec.snd (Primrec.const true)
      (hstep.comp ((Primrec.fst.comp (Primrec.fst.comp gp)).pair (Primrec.snd.comp gp))).to₂).of_eq
      fun ⟨n, sw⟩ => ?_
    have hgen : ∀ (b : Bool) (xs : WireCode),
        xs.foldl (fun acc e => acc && decide (e.1 < n ∧ e.2 < n)) b =
          (b && xs.all fun e => decide (e.1 < n ∧ e.2 < n)) := by
      intro b xs; induction xs generalizing b with
      | nil => simp
      | cons e rest ih =>
        simp only [List.foldl_cons, List.all_cons]
        rw [ih, Bool.and_assoc]
    simpa using hgen true sw
  have hand : Primrec (fun p : Bool × Bool => p.1 && p.2) :=
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const false)).of_eq
      fun ⟨a, b⟩ => by cases a <;> rfl
  have hgates : Computable (fun p : (Nat × Nat) × Nat =>
      generatorGateCodes M (List.replicate p.1.1 true) arityOf p.1.2 p.2) := by
    refine computable_list_filterMap
      (Primrec.list_range.to_comp.comp (hsize.to_comp.comp (Computable.fst.comp Computable.fst))) ?_
    let pq := Computable.fst.comp (Computable.fst.comp (Computable.fst (α := (Nat × Nat) × Nat) (β := Nat)))
    let pn := Computable.snd.comp (Computable.fst.comp (Computable.fst (α := (Nat × Nat) × Nat) (β := Nat)))
    let pi := Computable.snd.comp (Computable.fst (α := (Nat × Nat) × Nat) (β := Nat))
    let pj1 := Primrec.succ.to_comp.comp (Computable.snd (α := (Nat × Nat) × Nat) (β := Nat))
    let pdata := hrec.to_comp.comp (pq.pair (pi.pair (pj1.pair (Computable.const 0))))
    let psym := hfield.to_comp.comp (pq.pair (pdata.pair (Computable.const 1)))
    let psw := hswaps.to_comp.comp (pq.pair (pi.pair pj1))
    let pokSym := Computable.option_casesOn (ha.comp psym) (Computable.const false)
      (computable_nat_le_dec.to_comp.comp (Computable.snd.pair (pn.comp Computable.fst))).to₂
    let pokS := hokSw.to_comp.comp (pn.pair psw)
    have hraw : Computable (fun p : ((Nat × Nat) × Nat) × Nat =>
        let q := p.1.1.1; let n := p.1.1.2; let i := p.1.2; let j := p.2
        let data := M.record (List.replicate q true) i (j + 1) 0
        let sym := M.field (List.replicate q true) data 1
        let sw := M.swaps (List.replicate q true) i (j + 1)
        if Generator.enabled data = true then
          if ((match arityOf sym with | some k => decide (k ≤ n) | none => false) &&
              sw.all fun e => decide (e.1 < n ∧ e.2 < n)) = true then some (sym, sw) else none
        else none) :=
      (computable_bool_cond (hen.to_comp.comp pdata)
        (computable_bool_cond (hand.to_comp.comp (pokSym.pair pokS))
          (Primrec.option_some.to_comp.comp (psym.pair psw)) (Computable.const none))
        (Computable.const none)).of_eq fun ⟨⟨⟨q, n⟩, i⟩, j⟩ => by
        dsimp only; cases arityOf _ <;> rfl
    exact hraw.to₂
  have hblocks : Computable (fun p : Nat × Nat =>
      (List.range (M.size (List.replicate p.1 true))).filterMap fun i =>
        generatorBatchCode M (List.replicate p.1 true) arityOf p.2 (i + 1)) := by
    refine computable_list_filterMap
      (Primrec.list_range.to_comp.comp (hsize.to_comp.comp Computable.fst)) ?_
    let pq := Computable.fst.comp (Computable.fst (α := Nat × Nat) (β := Nat))
    let pn := Computable.snd.comp (Computable.fst (α := Nat × Nat) (β := Nat))
    let pi1 := Primrec.succ.to_comp.comp (Computable.snd (α := Nat × Nat) (β := Nat))
    let pdata := hrec.to_comp.comp (pq.pair (pi1.pair (Computable.const (0, 0))))
    let pwd := hfield.to_comp.comp (pq.pair (pdata.pair (Computable.const 1)))
    let pab := hfield.to_comp.comp (pq.pair (pdata.pair (Computable.const 2)))
    let psw := hswaps.to_comp.comp (pq.pair (pi1.pair (Computable.const 0)))
    let pfit := computable_nat_le_dec.to_comp.comp
      ((Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp pwd pab) pwd).pair pn)
    let pokS := hokSw.to_comp.comp (pn.pair psw)
    let pcond := hand.to_comp.comp ((hand.to_comp.comp ((hen.to_comp.comp pdata).pair pfit)).pair pokS)
    let pkind := computable_bool_cond
      (hhd.to_comp.comp ((primrec_list_getD []).to_comp.comp (pdata.pair (Computable.const 3))))
      (Computable.const (some 0)) (Computable.const none)
    let pgs := hgates.comp ((pq.pair pn).pair pi1)
    exact (computable_bool_cond pcond
      (Primrec.option_some.to_comp.comp (pwd.pair (pab.pair (psw.pair (pkind.pair pgs)))))
      (Computable.const none)).to₂
  have hn : Computable (fun q : Nat => (M.initial (List.replicate q true)).length) :=
    Primrec.list_length.to_comp.comp hinit.to_comp
  have hout : Computable (fun q : Nat =>
      let out := M.field (List.replicate q true) (M.record (List.replicate q true) 0 0 0) 1
      if out < (M.initial (List.replicate q true)).length then some out else none) := by
    let po := hfield.to_comp.comp
      (Computable.id.pair ((hrec.to_comp.comp (Computable.id.pair (Computable.const (0, 0, 0)))).pair (Computable.const 1)))
    have hlt := (Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
      (Primrec.const true) (Primrec.const false)).to_comp.comp (po.pair hn)
    exact (computable_bool_cond hlt (Primrec.option_some.to_comp.comp po) (Computable.const none)).of_eq
      fun q => by dsimp only; split <;> simp_all
  exact hn.pair (hinit.to_comp.pair
    ((hgates.comp ((Computable.id.pair hn).pair (Computable.const 0))).pair
      ((hblocks.comp (Computable.id.pair hn)).pair hout)))

/-- Forward translation: every `Relative.Coherent.Generator` over a library with computable
arity lookup compiles to a single `Nat.Partrec.Code` preserving totality, exact circuits,
exact score, `PolynomialResources`, and `OneBatch`/`FewBatches → SublogRounds`. -/
theorem generator_to_uniform_code {G : Type} [Encodable G] (lib : Library G)
    (M : Relative.Coherent.Generator) (arityOf : Nat → Option Nat)
    (harity : ∀ k, arityOf k = (Encodable.decode k : Option G).map lib.arity)
    (ha_comp : Computable arityOf) :
    ∃ code : Nat.Partrec.Code,
      TotalCircuitCode (V := Unit) lib code ∧
      PolynomialResources lib (Relative.Coherent.library M.verifier) code ∧
      (∀ q, circuitAt (V := Unit) lib code q =
        ⟨(M.initial (List.replicate q true)).length, M.circuit (List.replicate q true) lib⟩) ∧
      (∀ q O, UniformQuantumCircuit.score lib (Relative.Coherent.library M.verifier) code q O =
        M.success (List.replicate q true) lib O (orderedLayerLabel q O)) ∧
      (M.OneBatch lib → ∀ q, (circuitAt (V := Unit) lib code q).2.paidRounds ≤ 1) ∧
      (M.OneBatch lib → SublogRounds (V := Unit) lib code) ∧
      (M.FewBatches lib → SublogRounds (V := Unit) lib code) := by
  have hcomp : Computable (fun q : Nat => Encodable.encode (generatorCircuitCode M arityOf q)) :=
    Primrec.encode.to_comp.comp (computable_generatorCircuitCode M arityOf ha_comp)
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hcomp.partrec
  have hmem : ∀ q, Encodable.encode (generatorCircuitCode M arityOf q) ∈ code.eval q := by
    intro q; rw [hcode]
    have hdn : (Encodable.decode q : Option Nat) = some q := rfl
    simp only [hdn, Part.coe_some, Part.bind_some, Part.mem_map_iff]
    exact ⟨Encodable.encode (generatorCircuitCode M arityOf q), Part.mem_some _, rfl⟩
  have htot : TotalCircuitCode (V := Unit) lib code := fun q =>
    ⟨_, generatorCircuitCode M arityOf q, _, hmem q, Encodable.encodek _,
      readCircuit_generatorCircuitCode lib M arityOf harity q⟩
  have hca : ∀ q, circuitAt (V := Unit) lib code q =
      ⟨(M.initial (List.replicate q true)).length, M.circuit (List.replicate q true) lib⟩ := fun q =>
    circuitAt_of_generated lib code q _ _ _ (hmem q) (Encodable.encodek _)
      (readCircuit_generatorCircuitCode lib M arityOf harity q)
  have hpoly : PolynomialResources lib (Relative.Coherent.library M.verifier) code := by
    obtain ⟨d, N, hN⟩ := M.polynomial lib
    refine ⟨d, N, fun q hq => ?_⟩
    have hb := hN (List.replicate q true) (by simpa using hq)
    simp only [List.length_replicate] at hb
    dsimp only; rw [hca q]; dsimp only
    exact ⟨hb.2.2.2.1, hb.2.1, hb.2.2.1, fun t ht => ⟨(hb.2.2.2.2 t ht).2.1, (hb.2.2.2.2 t ht).2.2⟩⟩
  have hsc : ∀ q O, UniformQuantumCircuit.score lib (Relative.Coherent.library M.verifier) code q O =
      M.success (List.replicate q true) lib O (orderedLayerLabel q O) := fun q O => by
    unfold UniformQuantumCircuit.score; rw [hca q]; rfl
  have hone : M.OneBatch lib → ∀ q, (circuitAt (V := Unit) lib code q).2.paidRounds ≤ 1 := fun h q => by
    rw [hca q]; exact h (List.replicate q true)
  have hfew : M.FewBatches lib → SublogRounds (V := Unit) lib code := fun h δ hδ => by
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun q hq => ?_⟩
    rw [hca q]
    simpa [List.length_replicate] using hN (List.replicate q true) (by simpa using hq)
  exact ⟨code, htot, hpoly, hca, hsc, hone, fun h => hfew (M.few_of_one lib h), hfew⟩

/-- Specialization of `generator_to_uniform_code` to `elementaryLib` (no `arityOf` parameter needed). -/
theorem generator_to_uniform_code_elementary (M : Relative.Coherent.Generator) :
    ∃ code : Nat.Partrec.Code,
      TotalCircuitCode (V := Unit) elementaryLib code ∧
      PolynomialResources elementaryLib (Relative.Coherent.library M.verifier) code ∧
      (∀ q O, UniformQuantumCircuit.score elementaryLib (Relative.Coherent.library M.verifier) code q O =
        M.success (List.replicate q true) elementaryLib O (orderedLayerLabel q O)) ∧
      (M.FewBatches elementaryLib → SublogRounds (V := Unit) elementaryLib code) := by
  let arityOf (k : Nat) : Option Nat := (Encodable.decode k : Option ElementaryGate).map elementaryLib.arity
  obtain ⟨code, htot, hpoly, _, hsc, _, _, hfew⟩ :=
    generator_to_uniform_code elementaryLib M arityOf (fun _ => rfl) elementaryLib_arity_primrec.to_comp
  exact ⟨code, htot, hpoly, hsc, hfew⟩

/-- Combining `generator_to_uniform_code` + `unitToUniversalVerifier` transfers the
`UniformQuantumCircuit` separation on `universalRelativeVerifierLibrary` directly to
`Relative.Coherent.failures` for every computable-arity gate library. -/
theorem uniform_separation_implies_relative_failures {G : Type} [Encodable G] (lib : Library G)
    (arityOf : Nat → Option Nat)
    (harity : ∀ k, arityOf k = (Encodable.decode k : Option G).map lib.arity)
    (ha_comp : Computable arityOf) :
    ∃ O : Oracle, ∀ M : Relative.Coherent.Generator, M.FewBatches lib → ∀ floor : Nat, ∃ q ≥ floor,
      M.success (List.replicate q true) lib O (orderedLayerLabel q O) < 2 / 3 := by
  obtain ⟨O, hsep⟩ := UniformQuantumCircuit.uniform_circuit_separation lib universalRelativeVerifierLibrary
  refine ⟨O, fun M hfew floor => ?_⟩
  obtain ⟨code, htot, hpoly, hca, hsc, _, _, hsub⟩ :=
    generator_to_uniform_code lib M arityOf harity ha_comp
  obtain ⟨code', htot', hsc', hsub', hpoly'⟩ :=
    uniform_verifier_compile_code lib (unitToUniversalVerifier M.verifier) code htot
  have haddr : ∃ ea Na, ∀ q ≥ Na, ∀ s ∈ (circuitAt (V := Unit) lib code q).2.stages,
      s.layout.addressBits ≤ (q + 1) ^ ea := by
    obtain ⟨ea, Na, hNa⟩ := envelope ((Polynomial.X + 2) ^ M.degree)
    refine ⟨ea, Na, fun q hq => ?_⟩
    generalize hc : circuitAt (V := Unit) lib code q = cc
    rw [hca q] at hc; subst hc
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hs
    have hsb := (M.stage_bounds (List.replicate q true) lib t ht).2.1
    simp only [Program.stage, List.getElem?_eq_getElem ht, Option.getD_some] at hsb
    have hev := hNa q hq
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] at hev
    exact hsb.trans (by simpa [Generator.size] using hev)
  obtain ⟨q, hq, hbad⟩ := hsep code' htot' (hpoly' hpoly haddr) (hsub' (hsub hfew)) floor
  exact ⟨q, hq, by rwa [← hsc q O, ← hsc' q O]⟩

end ForwardRelativeToUniform

section ReverseUniformToRelative

/-- Whenever a `Relative.Coherent.Generator` satisfies `CircuitTableSpec M f`, its circuit on
unary input `1^q` equals the parsed `readCircuit (V := Unit) lib (f q)` circuit identically. -/
theorem CircuitTableSpec.toGenerator_spec {G : Type} [Encodable G] (lib : Library G)
    {M : Relative.Coherent.Generator} {f : Nat → CircuitCode} (hspec : CircuitTableSpec M f)
    (q : Nat) {c : (wires : Nat) × Program lib Unit wires}
    (hread : readCircuit (V := Unit) lib (f q) = some c) :
    (⟨(M.initial (List.replicate q true)).length, M.circuit (List.replicate q true) lib⟩ :
      (wires : Nat) × Program lib Unit wires) = c := by
  let w := List.replicate q true
  rcases hfq : f q with ⟨rw', input, prepare, stages, output⟩
  rw [hfq] at hread
  simp only [readCircuit] at hread
  split at hread
  · rename_i hlen_in
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hread
    rcases hread with ⟨bef, hbef, blk, hblk, out, hout, rfl⟩
    obtain ⟨hinit, hout_eq⟩ := hspec.init_eq q
    have hprep := hspec.prepare_eq q
    have hst := hspec.stages_eq q
    rw [hfq] at hinit hout_eq hprep hst
    dsimp only at hinit hout_eq hprep hst
    have hn_eq : (M.initial w).length = rw' := by rw [hinit, hlen_in]
    have hfilt_mapM : ∀ {α β : Type} (g : Nat → Option α) (rd : α → Option β) (ks : List Nat)
        (xs : List α) (ys : List β), ks.filterMap g = xs → xs.mapM rd = some ys →
        ks.filterMap (fun k => (g k).bind rd) = ys := by
      intro α β g rd ks; induction ks with
      | nil =>
        intro xs ys hx hy; subst hx; simp [List.mapM_nil] at hy; exact hy.symm
      | cons k rest ih =>
        intro xs ys hx hy; simp only [List.filterMap_cons] at hx ⊢
        cases hgk : g k with
        | none => rw [hgk] at hx; exact ih xs ys hx hy
        | some a =>
          rw [hgk] at hx; subst hx
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
          rcases hy with ⟨b, hb, ys', hys', rfl⟩
          simp [hb, ih _ _ rfl hys']
    have hgates_eq : ∀ i gs cs,
        (List.range (M.size w)).filterMap (fun j =>
          let data := M.record w i (j + 1) 0
          if Generator.enabled data then some (M.field w data 1, M.swaps w i (j + 1)) else none) = gs →
        gs.mapM (readGate lib rw') = some cs →
        M.gates w lib rw' i = cs := by
      intro i gs cs hfg hmg
      have h := hfilt_mapM _ (readGate lib rw') (List.range (M.size w)) gs cs hfg hmg
      refine (List.filterMap_congr fun j _ => ?_).trans h
      dsimp only; split <;> rfl
    have hbef_eq : M.gates w lib rw' 0 = bef := hgates_eq 0 prepare bef hprep hbef
    have hblk_eq : (List.range (M.size w)).filterMap (fun i => M.block w lib rw' (i + 1)) = blk := by
      have h := hfilt_mapM _ (readBatch (V := Unit) lib rw') (List.range (M.size w)) stages blk hst hblk
      have hsub : ∀ i ∈ List.range (M.size w), M.block w lib rw' (i + 1) =
          (let data := M.record w (i + 1) 0 0
           if Generator.enabled data then
             let gs := (List.range (M.size w)).filterMap fun j =>
               let gd := M.record w (i + 1) (j + 1) 0
               if Generator.enabled gd then some (M.field w gd 1, M.swaps w (i + 1) (j + 1)) else none
             some (M.field w data 1, M.field w data 2, M.swaps w (i + 1) 0,
               if (Relative.read data 3).headD false then some 0 else none, gs)
           else none).bind (readBatch (V := Unit) lib rw') := by
        intro i hi_mem; dsimp only [w]; simp only [Generator.block]
        let wq := List.replicate q true
        by_cases hen : Generator.enabled (M.record (List.replicate q true) (i + 1) 0 0) = true
        · let gs := (List.range (M.size (List.replicate q true))).filterMap fun j =>
            let gd := M.record (List.replicate q true) (i + 1) (j + 1) 0
            if Generator.enabled gd then
              some (M.field (List.replicate q true) gd 1, M.swaps (List.replicate q true) (i + 1) (j + 1))
            else none
          let bc : BatchCode := (M.field (List.replicate q true) (M.record (List.replicate q true) (i + 1) 0 0) 1,
            M.field (List.replicate q true) (M.record (List.replicate q true) (i + 1) 0 0) 2,
            M.swaps (List.replicate q true) (i + 1) 0,
            if (Relative.read (M.record (List.replicate q true) (i + 1) 0 0) 3).headD false then some 0 else none, gs)
          have hbc_mem : bc ∈ stages := by
            rw [← hst]; exact List.mem_filterMap.mpr ⟨i, hi_mem, by rw [ite_eq_left hen]⟩
          have hbc_ok : (readBatch (V := Unit) lib rw' bc).isSome := by
            have hmem_map : ∀ {α β : Type} (rd : α → Option β) (xs : List α) (ys : List β),
                xs.mapM rd = some ys → ∀ x ∈ xs, (rd x).isSome := by
              intro α β rd xs; induction xs with
              | nil => intro _ _ _ hx; cases hx
              | cons x rest ih =>
                intro ys hy z hz
                simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
                rcases hy with ⟨b, hb, ys', hys', rfl⟩
                rcases List.mem_cons.mp hz with rfl | hz'
                · simp [hb]
                · exact ih ys' hys' z hz'
            exact hmem_map _ stages blk hblk bc hbc_mem
          obtain ⟨st_val, hst_val⟩ := Option.isSome_iff_exists.mp hbc_ok
          simp only [readBatch, bc] at hst_val
          split at hst_val
          · rename_i hf
            simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst_val
            rcases hst_val with ⟨ord, hord, kd, hkd, cs, hcs, rfl⟩
            have hkd_eq : kd = if (Relative.read (M.record (List.replicate q true) (i + 1) 0 0) 3).headD false then .verifier () else .direct := by
              cases hb3 : (Relative.read (M.record (List.replicate q true) (i + 1) 0 0) 3).headD false
              · rw [hb3] at hkd; simp only [Bool.false_eq_true, ite_false] at hkd ⊢
                change some .direct = some kd at hkd; cases hkd; rfl
              · rw [hb3] at hkd; simp only [ite_true] at hkd ⊢
                change some (.verifier ()) = some kd at hkd; cases hkd; rfl
            have hge : M.gates (List.replicate q true) lib rw' (i + 1) = cs := hgates_eq (i + 1) gs cs rfl hcs
            dsimp only [gs] at hcs
            simp only [hen, hf, and_self, dite_true, hord, hge, ite_true, Option.bind_some,
              readBatch, hkd, hcs, hkd_eq, bind, pure]
          · cases hst_val
        · simp only [hen, Bool.false_eq_true, false_and, dite_false, ite_false, Option.bind_none]
      exact (List.filterMap_congr hsub).trans h
    -- Combine components along `hinit : M.initial w = input` and `hlen_in : input.length = rw'`.
    have hsigma : ∀ (lst : List Bool) (hl : lst = input),
        (⟨lst.length,
          Program.mk lst.get (M.gates w lib lst.length 0)
            ((List.range (M.size w)).filterMap fun i => M.block w lib lst.length (i + 1))
            (if h : M.field w (M.record w 0 0 0) 1 < lst.length then
              some ⟨M.field w (M.record w 0 0 0) 1, h⟩ else none)⟩ :
          (wires : Nat) × Program lib Unit wires) =
        ⟨rw', ⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), bef, blk, out⟩⟩ := by
      intro lst hl
      subst hl
      subst hlen_in
      rw [hbef_eq, hblk_eq]
      have hout' : (if h : M.field (List.replicate q true) (M.record (List.replicate q true) 0 0 0) 1 < lst.length then
          some ⟨M.field (List.replicate q true) (M.record (List.replicate q true) 0 0 0) 1, h⟩ else none) = out := by
        rw [← hout_eq] at hout
        by_cases h : M.field (List.replicate q true) (M.record (List.replicate q true) 0 0 0) 1 < lst.length <;>
          simp [readOutput, h] at hout ⊢ <;> exact hout
      rw [hout']; rfl
    exact hsigma (M.initial w) hinit
  · cases hread

-- Execution lemmas for `singleCircuitGenerator` (reverse fixed-circuit translation).
private theorem matchUnaryReg3_len (base hit miss : Nat) :
    ∀ n, (matchUnaryReg3 base hit miss n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp [matchUnaryReg3, matchUnaryReg3_len (base + 2) hit miss n]; omega

private theorem matchUnaryReg4_len (base hit miss : Nat) :
    ∀ n, (matchUnaryReg4 base hit miss n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp [matchUnaryReg4, matchUnaryReg4_len (base + 2) hit miss n]; omega

private theorem matchUnaryReg5_len (base hit miss : Nat) :
    ∀ n, (matchUnaryReg5 base hit miss n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp [matchUnaryReg5, matchUnaryReg5_len (base + 2) hit miss n]; omega

private theorem fetch_of_slice (P sub : Relative.Code) (base off : Nat) (ins : Relative.Instr)
    (hslice : ∀ k (hk : k < sub.length), P[base + k]? = some (sub[k]'hk))
    (hoff : off < sub.length) (hget : sub[off]'hoff = ins) (regs : Bank) :
    Relative.fetch P ⟨base + off, regs⟩ = ins := by
  simp [Relative.fetch, hslice off hoff, hget]

private theorem exec_matchUnaryReg3 (P : Relative.Code) (s : Nat) (r0 r1 r2 r4 r5 : Word)
    (hr0 : r0.length ≤ s) (hr1 : r1.length ≤ s) (hr2 : r2.length ≤ s)
    (hr4 : r4.length ≤ s) (hr5 : r5.length ≤ s) :
    ∀ (n base hit miss t cur : Nat)
      (_hslice : ∀ k (hk : k < (matchUnaryReg3 base hit miss n).length),
        P[base + k]? = some ((matchUnaryReg3 base hit miss n)[k]'hk))
      (_ht : 2 * n + 1 ≤ t) (_hcur : cur ≤ s),
      ∃ t' ≤ 2 * n + 1, ∃ rem : Word, rem.length ≤ cur ∧
        Relative.Coherent.execute P s t ⟨base, [r0, r1, r2, List.replicate cur true, r4, r5]⟩ =
        Relative.Coherent.execute P s (t - t')
          ⟨if cur = n then hit else miss, [r0, r1, r2, rem, r4, r5]⟩
  | 0, base, hit, miss, t, cur, hslice, ht, _ => by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
    have hf : Relative.fetch P ⟨base, [r0, r1, r2, List.replicate cur true, r4, r5]⟩ = .empty 3 hit miss := by
      have h := fetch_of_slice P _ base 0 (.empty 3 hit miss) hslice (by simp [matchUnaryReg3]) rfl
        [r0, r1, r2, List.replicate cur true, r4, r5]
      rwa [Nat.add_zero] at h
    refine ⟨1, le_rfl, List.replicate cur true, by simp, ?_⟩
    rw [show 1 + t' = t' + 1 by omega, Relative.Coherent.execute, hf]
    simp only [Relative.read, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.add_sub_cancel]
    cases cur <;> simp
  | n + 1, base, hit, miss, t, cur, hslice, ht, hcur => by
    have h0 := fetch_of_slice P _ base 0 (.empty 3 miss (base + 1)) hslice (by simp [matchUnaryReg3]) rfl
      [r0, r1, r2, List.replicate cur true, r4, r5]
    simp only [Nat.add_zero] at h0
    cases cur with
    | zero =>
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
      refine ⟨1, by omega, [], by simp, ?_⟩
      rw [show 2 * (n + 1) + 1 + t' = (2 * (n + 1) + t') + 1 by omega, Relative.Coherent.execute, h0]
      simp [Relative.read]
    | succ c =>
      have h1 := fetch_of_slice P _ base 1
        (.go ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.tail 3], [.reg 4], [.reg 5]]⟩)
        hslice (by simp [matchUnaryReg3]) rfl [r0, r1, r2, List.replicate (c + 1) true, r4, r5]
      have hsub : ∀ k (hk : k < (matchUnaryReg3 (base + 2) hit miss n).length),
          P[(base + 2) + k]? = some ((matchUnaryReg3 (base + 2) hit miss n)[k]'hk) := fun k hk => by
        have := hslice (k + 2) (by simp [matchUnaryReg3]; omega)
        simpa [matchUnaryReg3, Nat.add_assoc, Nat.add_comm 2 k] using this
      obtain ⟨t', ht', rem, hrem, ih⟩ := exec_matchUnaryReg3 P s r0 r1 r2 r4 r5 hr0 hr1 hr2 hr4 hr5
        n (base + 2) hit miss (t - 2) c hsub (by omega) (by omega)
      refine ⟨t' + 2, by omega, rem, by omega, ?_⟩
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [hu, show 2 + u = (u + 1) + 1 by omega, Relative.Coherent.execute, h0]
      simp only [Relative.read, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ite_false]
      rw [Relative.Coherent.execute, h1]
      have hent : Relative.Jump.enter ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.tail 3], [.reg 4], [.reg 5]]⟩
          s [r0, r1, r2, List.replicate (c + 1) true, r4, r5] [] =
          ⟨base + 2, [r0, r1, r2, List.replicate c true, r4, r5]⟩ := by
        simp [Relative.Jump.enter, Relative.value, Relative.Arg.eval, Relative.read,
          List.take_of_length_le hr0, List.take_of_length_le hr1, List.take_of_length_le hr2,
          List.take_of_length_le (show (List.replicate c true).length ≤ s by simp; omega),
          List.take_of_length_le hr4, List.take_of_length_le hr5]
      dsimp only
      rw [hent, show u = t - 2 by omega, ih]
      simp

private theorem exec_matchUnaryReg4 (P : Relative.Code) (s : Nat) (r0 r1 r2 r3 r5 : Word)
    (hr0 : r0.length ≤ s) (hr1 : r1.length ≤ s) (hr2 : r2.length ≤ s)
    (hr3 : r3.length ≤ s) (hr5 : r5.length ≤ s) :
    ∀ (n base hit miss t cur : Nat)
      (_hslice : ∀ k (hk : k < (matchUnaryReg4 base hit miss n).length),
        P[base + k]? = some ((matchUnaryReg4 base hit miss n)[k]'hk))
      (_ht : 2 * n + 1 ≤ t) (_hcur : cur ≤ s),
      ∃ t' ≤ 2 * n + 1, ∃ rem : Word, rem.length ≤ cur ∧
        Relative.Coherent.execute P s t ⟨base, [r0, r1, r2, r3, List.replicate cur true, r5]⟩ =
        Relative.Coherent.execute P s (t - t')
          ⟨if cur = n then hit else miss, [r0, r1, r2, r3, rem, r5]⟩
  | 0, base, hit, miss, t, cur, hslice, ht, _ => by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
    have hf : Relative.fetch P ⟨base, [r0, r1, r2, r3, List.replicate cur true, r5]⟩ = .empty 4 hit miss := by
      have h := fetch_of_slice P _ base 0 (.empty 4 hit miss) hslice (by simp [matchUnaryReg4]) rfl
        [r0, r1, r2, r3, List.replicate cur true, r5]
      rwa [Nat.add_zero] at h
    refine ⟨1, le_rfl, List.replicate cur true, by simp, ?_⟩
    rw [show 1 + t' = t' + 1 by omega, Relative.Coherent.execute, hf]
    simp only [Relative.read, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.add_sub_cancel]
    cases cur <;> simp
  | n + 1, base, hit, miss, t, cur, hslice, ht, hcur => by
    have h0 := fetch_of_slice P _ base 0 (.empty 4 miss (base + 1)) hslice (by simp [matchUnaryReg4]) rfl
      [r0, r1, r2, r3, List.replicate cur true, r5]
    simp only [Nat.add_zero] at h0
    cases cur with
    | zero =>
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
      refine ⟨1, by omega, [], by simp, ?_⟩
      rw [show 2 * (n + 1) + 1 + t' = (2 * (n + 1) + t') + 1 by omega, Relative.Coherent.execute, h0]
      simp [Relative.read]
    | succ c =>
      have h1 := fetch_of_slice P _ base 1
        (.go ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.reg 3], [.tail 4], [.reg 5]]⟩)
        hslice (by simp [matchUnaryReg4]) rfl [r0, r1, r2, r3, List.replicate (c + 1) true, r5]
      have hsub : ∀ k (hk : k < (matchUnaryReg4 (base + 2) hit miss n).length),
          P[(base + 2) + k]? = some ((matchUnaryReg4 (base + 2) hit miss n)[k]'hk) := fun k hk => by
        have := hslice (k + 2) (by simp [matchUnaryReg4]; omega)
        simpa [matchUnaryReg4, Nat.add_assoc, Nat.add_comm 2 k] using this
      obtain ⟨t', ht', rem, hrem, ih⟩ := exec_matchUnaryReg4 P s r0 r1 r2 r3 r5 hr0 hr1 hr2 hr3 hr5
        n (base + 2) hit miss (t - 2) c hsub (by omega) (by omega)
      refine ⟨t' + 2, by omega, rem, by omega, ?_⟩
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [hu, show 2 + u = (u + 1) + 1 by omega, Relative.Coherent.execute, h0]
      simp only [Relative.read, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ite_false]
      rw [Relative.Coherent.execute, h1]
      have hent : Relative.Jump.enter ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.reg 3], [.tail 4], [.reg 5]]⟩
          s [r0, r1, r2, r3, List.replicate (c + 1) true, r5] [] =
          ⟨base + 2, [r0, r1, r2, r3, List.replicate c true, r5]⟩ := by
        simp [Relative.Jump.enter, Relative.value, Relative.Arg.eval, Relative.read,
          List.take_of_length_le hr0, List.take_of_length_le hr1, List.take_of_length_le hr2,
          List.take_of_length_le hr3,
          List.take_of_length_le (show (List.replicate c true).length ≤ s by simp; omega),
          List.take_of_length_le hr5]
      dsimp only
      rw [hent, show u = t - 2 by omega, ih]
      simp

private theorem exec_matchUnaryReg5 (P : Relative.Code) (s : Nat) (r0 r1 r2 r3 r4 : Word)
    (hr0 : r0.length ≤ s) (hr1 : r1.length ≤ s) (hr2 : r2.length ≤ s)
    (hr3 : r3.length ≤ s) (hr4 : r4.length ≤ s) :
    ∀ (n base hit miss t cur : Nat)
      (_hslice : ∀ k (hk : k < (matchUnaryReg5 base hit miss n).length),
        P[base + k]? = some ((matchUnaryReg5 base hit miss n)[k]'hk))
      (_ht : 2 * n + 1 ≤ t) (_hcur : cur ≤ s),
      ∃ t' ≤ 2 * n + 1, ∃ rem : Word, rem.length ≤ cur ∧
        Relative.Coherent.execute P s t ⟨base, [r0, r1, r2, r3, r4, List.replicate cur true]⟩ =
        Relative.Coherent.execute P s (t - t')
          ⟨if cur = n then hit else miss, [r0, r1, r2, r3, r4, rem]⟩
  | 0, base, hit, miss, t, cur, hslice, ht, _ => by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
    have hf : Relative.fetch P ⟨base, [r0, r1, r2, r3, r4, List.replicate cur true]⟩ = .empty 5 hit miss := by
      have h := fetch_of_slice P _ base 0 (.empty 5 hit miss) hslice (by simp [matchUnaryReg5]) rfl
        [r0, r1, r2, r3, r4, List.replicate cur true]
      rwa [Nat.add_zero] at h
    refine ⟨1, le_rfl, List.replicate cur true, by simp, ?_⟩
    rw [show 1 + t' = t' + 1 by omega, Relative.Coherent.execute, hf]
    simp only [Relative.read, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.add_sub_cancel]
    cases cur <;> simp
  | n + 1, base, hit, miss, t, cur, hslice, ht, hcur => by
    have h0 := fetch_of_slice P _ base 0 (.empty 5 miss (base + 1)) hslice (by simp [matchUnaryReg5]) rfl
      [r0, r1, r2, r3, r4, List.replicate cur true]
    simp only [Nat.add_zero] at h0
    cases cur with
    | zero =>
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
      refine ⟨1, by omega, [], by simp, ?_⟩
      rw [show 2 * (n + 1) + 1 + t' = (2 * (n + 1) + t') + 1 by omega, Relative.Coherent.execute, h0]
      simp [Relative.read]
    | succ c =>
      have h1 := fetch_of_slice P _ base 1
        (.go ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.reg 3], [.reg 4], [.tail 5]]⟩)
        hslice (by simp [matchUnaryReg5]) rfl [r0, r1, r2, r3, r4, List.replicate (c + 1) true]
      have hsub : ∀ k (hk : k < (matchUnaryReg5 (base + 2) hit miss n).length),
          P[(base + 2) + k]? = some ((matchUnaryReg5 (base + 2) hit miss n)[k]'hk) := fun k hk => by
        have := hslice (k + 2) (by simp [matchUnaryReg5]; omega)
        simpa [matchUnaryReg5, Nat.add_assoc, Nat.add_comm 2 k] using this
      obtain ⟨t', ht', rem, hrem, ih⟩ := exec_matchUnaryReg5 P s r0 r1 r2 r3 r4 hr0 hr1 hr2 hr3 hr4
        n (base + 2) hit miss (t - 2) c hsub (by omega) (by omega)
      refine ⟨t' + 2, by omega, rem, by omega, ?_⟩
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [hu, show 2 + u = (u + 1) + 1 by omega, Relative.Coherent.execute, h0]
      simp only [Relative.read, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ite_false]
      rw [Relative.Coherent.execute, h1]
      have hent : Relative.Jump.enter ⟨base + 2, [[.reg 0], [.reg 1], [.reg 2], [.reg 3], [.reg 4], [.tail 5]]⟩
          s [r0, r1, r2, r3, r4, List.replicate (c + 1) true] [] =
          ⟨base + 2, [r0, r1, r2, r3, r4, List.replicate c true]⟩ := by
        simp [Relative.Jump.enter, Relative.value, Relative.Arg.eval, Relative.read,
          List.take_of_length_le hr0, List.take_of_length_le hr1, List.take_of_length_le hr2,
          List.take_of_length_le hr3, List.take_of_length_le hr4,
          List.take_of_length_le (show (List.replicate c true).length ≤ s by simp; omega)]
      dsimp only
      rw [hent, show u = t - 2 by omega, ih]
      simp

private def lookupEntry (i j k : Nat) : List (Nat × Nat × Nat × Bank) → Bank
  | [] => []
  | (a, b, c, bank) :: rest => if i = a ∧ j = b ∧ k = c then bank else lookupEntry i j k rest

private theorem foldr_max_le' : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr max 0
  | [], _, hx => by cases hx
  | a :: xs, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact le_max_left _ _
    · exact (foldr_max_le' xs x hx').trans (le_max_right _ _)

private theorem dispatchEntry_len (base : Nat) (e : Nat × Nat × Nat × Bank) :
    (dispatchEntryCode base e).length = 1 + (2 * e.1 + 1) + (2 * e.2.1 + 1) + (2 * e.2.2.1 + 1) + 1 := by
  rcases e with ⟨i, j, k, bank⟩
  simp [dispatchEntryCode, matchUnaryReg3_len, matchUnaryReg4_len, matchUnaryReg5_len]; omega

private theorem exec_dispatchEntries (P : Relative.Code) (s i j k : Nat)
    (hhalt : P[1]? = some (.halt [])) (hi : i ≤ s) (hj : j ≤ s) (hk : k ≤ s) :
    ∀ (es : List (Nat × Nat × Nat × Bank)) (base t : Nat) (extra : List Word)
      (_hslice : ∀ m (hm : m < (dispatchEntriesCode base es).length),
        P[base + m]? = some ((dispatchEntriesCode base es)[m]'hm))
      (_hdim : entriesMaxDim es ≤ s)
      (_ht : (dispatchEntriesCode base es).length + 1 ≤ t),
      Relative.Coherent.execute P s t
          ⟨base, List.replicate i true :: List.replicate j true :: List.replicate k true :: extra⟩ =
        lookupEntry i j k es
  | [], base, t, extra, hslice, _, ht => by
    simp only [dispatchEntriesCode, List.length_singleton] at ht
    have h0 : Relative.fetch P ⟨base, List.replicate i true :: List.replicate j true :: List.replicate k true :: extra⟩ =
        .go ⟨1, []⟩ := by
      have h := fetch_of_slice P _ base 0 (.go ⟨1, []⟩) hslice (by simp [dispatchEntriesCode]) rfl
        (List.replicate i true :: List.replicate j true :: List.replicate k true :: extra)
      rwa [Nat.add_zero] at h
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 1 + 1 + u = (u + 1) + 1 by omega, Relative.Coherent.execute, h0]
    simp only [Relative.Jump.enter, List.map_nil]
    rw [Relative.Coherent.execute]
    simp [Relative.fetch, hhalt, lookupEntry]
  | (a, b, c, bank) :: rest, base, t, extra, hslice, hdim, ht => by
    let blk := dispatchEntryCode base (a, b, c, bank)
    have hbl : blk.length = 1 + (2 * a + 1) + (2 * b + 1) + (2 * c + 1) + 1 :=
      dispatchEntry_len base (a, b, c, bank)
    have hpc_miss : base + 1 + (2 * a + 1) + (2 * b + 1) + (2 * c + 1) + 1 = base + blk.length := by
      omega
    have hblk_slice : ∀ m (hm : m < blk.length), P[base + m]? = some (blk[m]'hm) := fun m hm => by
      have hm' : m < (blk ++ dispatchEntriesCode (base + blk.length) rest).length := by
        rw [List.length_append]; omega
      have h := hslice m hm'
      change P[base + m]? = some ((blk ++ dispatchEntriesCode (base + blk.length) rest)[m]'hm') at h
      rwa [List.getElem_append_left hm] at h
    have hrest_slice : ∀ m (hm : m < (dispatchEntriesCode (base + blk.length) rest).length),
        P[(base + blk.length) + m]? = some ((dispatchEntriesCode (base + blk.length) rest)[m]'hm) := fun m hm => by
      have hm' : blk.length + m < (blk ++ dispatchEntriesCode (base + blk.length) rest).length := by
        rw [List.length_append]; omega
      have h := hslice (blk.length + m) hm'
      change P[base + (blk.length + m)]? = some ((blk ++ dispatchEntriesCode (base + blk.length) rest)[blk.length + m]'hm') at h
      rw [← Nat.add_assoc, List.getElem_append_right (Nat.le_add_right _ _)] at h
      simpa using h
    have hdim_head : a ≤ s ∧ b ≤ s ∧ c ≤ s ∧ ∀ w ∈ bank, w.length ≤ s := by
      simp only [entriesMaxDim, List.map_cons, List.foldr_cons] at hdim
      have h1 : max a (max b (max c ((bank.map List.length).foldr max 0))) ≤ s :=
        (le_max_left _ _).trans hdim
      refine ⟨(le_max_left _ _).trans h1, (le_max_left _ _).trans ((le_max_right _ _).trans h1),
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1)),
        fun w hw => (foldr_max_le' _ _ (List.mem_map_of_mem hw)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1)))⟩
    have hdim_rest : entriesMaxDim rest ≤ s := (le_max_right _ _).trans hdim
    have hlen_tot : (dispatchEntriesCode base ((a, b, c, bank) :: rest)).length =
        blk.length + (dispatchEntriesCode (base + blk.length) rest).length := by
      simp [dispatchEntriesCode, blk]
    let ui := List.replicate i true
    let uj := List.replicate j true
    let uk := List.replicate k true
    have hui : ui.length ≤ s := by simp [ui, hi]
    have huj : uj.length ≤ s := by simp [uj, hj]
    have huk : uk.length ≤ s := by simp [uk, hk]
    have hgo0 : Relative.fetch P ⟨base, ui :: uj :: uk :: extra⟩ =
        .go ⟨base + 1, [[.reg 0], [.reg 1], [.reg 2], [.reg 0], [.reg 1], [.reg 2]]⟩ := by
      simpa [blk, dispatchEntryCode] using
        fetch_of_slice P blk base 0 _ hblk_slice (by omega) (by simp [blk, dispatchEntryCode]) _
    obtain ⟨t1, ht1⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
    rw [ht1, show 1 + t1 = t1 + 1 by omega, Relative.Coherent.execute, hgo0]
    have hent0 : Relative.Jump.enter ⟨base + 1, [[.reg 0], [.reg 1], [.reg 2], [.reg 0], [.reg 1], [.reg 2]]⟩
        s (ui :: uj :: uk :: extra) [] = ⟨base + 1, [ui, uj, uk, ui, uj, uk]⟩ := by
      simp [Relative.Jump.enter, Relative.value, Relative.Arg.eval, Relative.read,
        List.take_of_length_le hui, List.take_of_length_le huj, List.take_of_length_le huk]
    dsimp only; rw [hent0]
    let pcI := base + 1
    let pcJ := pcI + (2 * a + 1)
    let pcK := pcJ + (2 * b + 1)
    let pcHit := pcK + (2 * c + 1)
    let pcMiss := pcHit + 1
    have hsI : ∀ m (hm : m < (matchUnaryReg3 pcI pcJ pcMiss a).length),
        P[pcI + m]? = some ((matchUnaryReg3 pcI pcJ pcMiss a)[m]'hm) := fun m hm => by
      have hm0 : m < 2 * a + 1 := by rwa [matchUnaryReg3_len] at hm
      have h := hblk_slice (1 + m) (by omega)
      rw [show base + (1 + m) = pcI + m by omega, ← List.getElem?_eq_getElem] at h
      rw [h, ← List.getElem?_eq_getElem]
      dsimp only [blk, dispatchEntryCode]
      rw [List.getElem?_append_left (by simp [matchUnaryReg3_len, matchUnaryReg4_len, matchUnaryReg5_len]; omega),
        List.getElem?_append_left (by simp [matchUnaryReg3_len, matchUnaryReg4_len]; omega),
        List.getElem?_append_left (by simp [matchUnaryReg3_len]; omega),
        List.getElem?_append_right (by simp)]
      simp [pcI, pcJ, pcK, pcHit, pcMiss]
    have hsJ : ∀ m (hm : m < (matchUnaryReg4 pcJ pcK pcMiss b).length),
        P[pcJ + m]? = some ((matchUnaryReg4 pcJ pcK pcMiss b)[m]'hm) := fun m hm => by
      have hm0 : m < 2 * b + 1 := by rwa [matchUnaryReg4_len] at hm
      have h := hblk_slice (1 + (2 * a + 1) + m) (by omega)
      rw [show base + (1 + (2 * a + 1) + m) = pcJ + m by omega, ← List.getElem?_eq_getElem] at h
      rw [h, ← List.getElem?_eq_getElem]
      dsimp only [blk, dispatchEntryCode]
      rw [List.getElem?_append_left (by simp [matchUnaryReg3_len, matchUnaryReg4_len, matchUnaryReg5_len]; omega),
        List.getElem?_append_left (by simp [matchUnaryReg3_len, matchUnaryReg4_len]; omega),
        List.getElem?_append_right (by simp [matchUnaryReg3_len]; omega)]
      simp only [List.length_append, List.length_singleton, matchUnaryReg3_len,
        show 1 + (2 * a + 1) + m - (1 + (2 * a + 1)) = m by omega, pcI, pcJ, pcK, pcHit, pcMiss]
    have hsK : ∀ m (hm : m < (matchUnaryReg5 pcK pcHit pcMiss c).length),
        P[pcK + m]? = some ((matchUnaryReg5 pcK pcHit pcMiss c)[m]'hm) := fun m hm => by
      have hm0 : m < 2 * c + 1 := by rwa [matchUnaryReg5_len] at hm
      have h := hblk_slice (1 + (2 * a + 1) + (2 * b + 1) + m) (by omega)
      rw [show base + (1 + (2 * a + 1) + (2 * b + 1) + m) = pcK + m by omega, ← List.getElem?_eq_getElem] at h
      rw [h, ← List.getElem?_eq_getElem]
      dsimp only [blk, dispatchEntryCode]
      rw [List.getElem?_append_left (by simp [matchUnaryReg3_len, matchUnaryReg4_len, matchUnaryReg5_len]; omega),
        List.getElem?_append_right (by simp [matchUnaryReg3_len, matchUnaryReg4_len]; omega)]
      simp only [List.length_append, List.length_singleton, matchUnaryReg3_len, matchUnaryReg4_len,
        show 1 + (2 * a + 1) + (2 * b + 1) + m - (1 + (2 * a + 1) + (2 * b + 1)) = m by omega,
        pcI, pcJ, pcK, pcHit, pcMiss]
    obtain ⟨ti, hti, ri, hri, heI⟩ :=
      exec_matchUnaryReg3 P s ui uj uk uj uk hui huj huk huj huk a pcI pcJ pcMiss t1 i hsI (by omega) hi
    rw [heI]
    by_cases hia : i = a
    · simp only [hia, ite_true]
      obtain ⟨tj, htj, rj, hrj, heJ⟩ :=
        exec_matchUnaryReg4 P s ui uj uk ri uk hui huj huk (hri.trans hi) huk b pcJ pcK pcMiss (t1 - ti) j hsJ (by omega) hj
      rw [heJ]
      by_cases hjb : j = b
      · simp only [hjb, ite_true]
        obtain ⟨tk, htk, rk, hrk, heK⟩ :=
          exec_matchUnaryReg5 P s ui uj uk ri rj hui huj huk (hri.trans hi) (hrj.trans hj) c pcK pcHit pcMiss (t1 - ti - tj) k hsK (by omega) hk
        rw [heK]
        by_cases hkc : k = c
        · simp only [hkc, ite_true]
          have hhit_idx : P[pcHit]? = some (.go ⟨1, bank.map fun w => [.lit w]⟩) := by
            have h := hblk_slice (1 + (2 * a + 1) + (2 * b + 1) + (2 * c + 1)) (by omega)
            rw [show base + (1 + (2 * a + 1) + (2 * b + 1) + (2 * c + 1)) = pcHit by omega,
              ← List.getElem?_eq_getElem] at h
            rw [h]; dsimp only [blk, dispatchEntryCode]
            rw [List.getElem?_append_right (by simp [matchUnaryReg3_len, matchUnaryReg4_len, matchUnaryReg5_len]; omega)]
            simp only [List.length_append, List.length_singleton, matchUnaryReg3_len,
              matchUnaryReg4_len, matchUnaryReg5_len,
              show 1 + (2 * a + 1) + (2 * b + 1) + (2 * c + 1) -
                (1 + (2 * a + 1) + (2 * b + 1) + (2 * c + 1)) = 0 by omega,
              List.getElem?_cons_zero]
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t1 - ti - tj - tk by omega)
          rw [hu, show 2 + u = (u + 1) + 1 by omega, Relative.Coherent.execute]
          simp only [Relative.fetch, hhit_idx, Option.getD_some, Relative.Jump.enter]
          rw [Relative.Coherent.execute]
          simp only [Relative.fetch, hhalt, Option.getD_some, lookupEntry, and_self, ite_true]
          rw [List.map_map]
          have hbank_id : ∀ xs : Bank, (∀ w ∈ xs, w.length ≤ s) →
              xs.map ((fun e => (e.flatMap (Relative.Arg.eval [ui, uj, uk, ri, rj, rk] [])).take s) ∘
                fun w => [.lit w]) = xs := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons w rest ih =>
              intro hx
              exact congrArg₂ List.cons
                (by simp [Relative.Arg.eval,
                  List.take_of_length_le (hx w List.mem_cons_self)])
                (ih fun u hu => hx u (List.mem_cons_of_mem _ hu))
          exact hbank_id bank hdim_head.2.2.2
        · simp only [hkc, ite_false, lookupEntry, and_false, ite_false]
          rw [← hia, ← hjb, show pcMiss = base + blk.length from hpc_miss]
          exact exec_dispatchEntries P s i j k hhalt hi hj hk rest (base + blk.length) (t1 - ti - tj - tk) [ri, rj, rk]
            hrest_slice hdim_rest (by rw [hlen_tot] at ht; omega)
      · simp only [hjb, ite_false, lookupEntry, false_and, and_false, ite_false]
        rw [← hia, show pcMiss = base + blk.length from hpc_miss]
        exact exec_dispatchEntries P s i j k hhalt hi hj hk rest (base + blk.length) (t1 - ti - tj) [ri, rj, uk]
          hrest_slice hdim_rest (by rw [hlen_tot] at ht; omega)
    · simp only [hia, ite_false, lookupEntry, false_and, ite_false]
      rw [show pcMiss = base + blk.length from hpc_miss]
      exact exec_dispatchEntries P s i j k hhalt hi hj hk rest (base + blk.length) (t1 - ti) [ri, uj, uk]
        hrest_slice hdim_rest (by rw [hlen_tot] at ht; omega)

private theorem lookupEntry_of_nodup (i j k : Nat) (bk : Bank)
    (es : List (Nat × Nat × Nat × Bank))
    (hmem : (i, j, k, bk) ∈ es)
    (huniq : ∀ b₁ b₂, (i, j, k, b₁) ∈ es → (i, j, k, b₂) ∈ es → b₁ = b₂) :
    lookupEntry i j k es = bk := by
  induction es with
  | nil => cases hmem
  | cons e rest ih =>
    rcases e with ⟨a, b, c, bank⟩
    rcases List.mem_cons.mp hmem with h | h
    · cases h; simp [lookupEntry]
    · by_cases heq : i = a ∧ j = b ∧ k = c
      · rcases heq with ⟨rfl, rfl, rfl⟩
        simp only [lookupEntry, and_self, ite_true]
        exact huniq bank bk List.mem_cons_self (List.mem_cons_of_mem _ h)
      · simp only [lookupEntry, heq, ite_false]
        exact ih h (fun b₁ b₂ h1 h2 => huniq b₁ b₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2))

private theorem lookupEntry_eq_nil (i j k : Nat) (es : List (Nat × Nat × Nat × Bank))
    (hnone : ∀ bk, (i, j, k, bk) ∉ es) : lookupEntry i j k es = [] := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a, b, c, bank⟩
    have hne : ¬ (i = a ∧ j = b ∧ k = c) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hnone bank List.mem_cons_self
    simp only [lookupEntry, hne, ite_false]
    exact ih (fun bk hb => hnone bk (List.mem_cons_of_mem _ hb))

private theorem zipIdx_mem {α : Type} : ∀ (start : Nat) (xs : List α) (p : Nat × α),
    p ∈ zipIdx start xs ↔ ∃ h1 : start ≤ p.1, ∃ h2 : p.1 < start + xs.length, xs[p.1 - start]'(by omega) = p.2
  | start, [], p => by simp only [zipIdx, List.not_mem_nil, List.length_nil, Nat.add_zero, false_iff, not_exists]; omega
  | start, x :: rest, (idx, y) => by
    simp only [zipIdx, List.mem_cons, Prod.mk.injEq, zipIdx_mem (start + 1) rest, List.length_cons]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨le_rfl, by omega, by simp⟩
      · refine ⟨by omega, by omega, ?_⟩
        have heq : (x :: rest)[idx - start]'(by simp; omega) = rest[idx - (start + 1)]'(by omega) := by
          have : (x :: rest)[idx - start]'(by simp; omega) =
              (x :: rest)[(idx - (start + 1)) + 1]'(by simp; omega) := by
            congr 1; omega
          exact this.trans rfl
        exact heq.trans h3
    · rintro ⟨h1, h2, h3⟩
      by_cases hi : idx = start
      · subst hi; simp at h3; exact .inl ⟨rfl, h3.symm⟩
      · right; refine ⟨by omega, by omega, ?_⟩
        have heq : (x :: rest)[idx - start]'(by simp; omega) = rest[idx - (start + 1)]'(by omega) := by
          have : (x :: rest)[idx - start]'(by simp; omega) =
              (x :: rest)[(idx - (start + 1)) + 1]'(by simp; omega) := by
            congr 1; omega
          exact this.trans rfl
        exact heq.symm.trans h3

private theorem zipIdx_zero_mem {α : Type} (xs : List α) (p : Nat × α) :
    p ∈ zipIdx 0 xs ↔ ∃ h : p.1 < xs.length, xs[p.1]'h = p.2 := by
  rw [zipIdx_mem]; constructor
  · rintro ⟨_, h2, h3⟩; exact ⟨by omega, by simpa using h3⟩
  · rintro ⟨h, h3⟩; exact ⟨Nat.zero_le _, by omega, by simpa using h3⟩

private theorem mem_swapEntries {i j i' j' k' : Nat} {sw : WireCode} {bk : Bank} :
    (i', j', k', bk) ∈ swapEntries i j sw ↔
      i' = i ∧ j' = j ∧ ∃ (k : Nat) (hk : k < sw.length), k' = k + 1 ∧
        bk = [[true], List.replicate (sw[k]'hk).1 true, List.replicate (sw[k]'hk).2 true] := by
  simp only [swapEntries, List.mem_map, Prod.exists, zipIdx_zero_mem]
  constructor
  · rintro ⟨k, a, b, ⟨hk, hg⟩, he⟩; cases he
    exact ⟨rfl, rfl, k, hk, rfl, by rw [hg]⟩
  · rintro ⟨rfl, rfl, k, hk, rfl, rfl⟩
    exact ⟨k, (sw[k]'hk).1, (sw[k]'hk).2, ⟨hk, rfl⟩, rfl⟩

private theorem mem_gateListEntries {i i' j' k' : Nat} {gs : List GateCode} {bk : Bank} :
    (i', j', k', bk) ∈ gateListEntries i gs ↔
      i' = i ∧ ∃ (j : Nat) (hj : j < gs.length), j' = j + 1 ∧
        ((k' = 0 ∧ bk = [[true], List.replicate (gs[j]'hj).1 true]) ∨
          ∃ (k : Nat) (hk : k < (gs[j]'hj).2.length), k' = k + 1 ∧
            bk = [[true], List.replicate ((gs[j]'hj).2[k]'hk).1 true,
              List.replicate ((gs[j]'hj).2[k]'hk).2 true]) := by
  simp only [gateListEntries, List.mem_flatMap, Prod.exists, zipIdx_zero_mem,
    List.mem_cons, Prod.mk.injEq, mem_swapEntries]
  constructor
  · rintro ⟨j, sym, sw, ⟨hj, hg⟩, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, k, hk, rfl, rfl⟩⟩
    · exact ⟨rfl, j, hj, rfl, .inl ⟨rfl, by rw [hg]⟩⟩
    · rcases hg' : gs[j]'hj with ⟨s', w'⟩
      rw [hg'] at hg; cases hg
      refine ⟨rfl, j, hj, rfl, ?_⟩
      simp only [hg']; exact .inr ⟨k, hk, rfl, rfl⟩
  · rintro ⟨rfl, j, hj, rfl, ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩
    · exact ⟨j, (gs[j]'hj).1, (gs[j]'hj).2, ⟨hj, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨j, (gs[j]'hj).1, (gs[j]'hj).2, ⟨hj, rfl⟩, .inr ⟨rfl, rfl, k, hk, rfl, rfl⟩⟩

private theorem filterMap_range_eq_list {α : Type} (N : Nat) (xs : List α) (hN : xs.length ≤ N)
    (g : Nat → Option α) (hval : ∀ k < N, g k = xs[k]?) :
    (List.range N).filterMap g = xs := by
  have h1 : (List.range N).filterMap g = (List.range N).filterMap (fun k => xs[k]?) :=
    List.filterMap_congr fun k hk => hval k (List.mem_range.mp hk)
  rw [h1]
  have hgen : ∀ (M : Nat) (ys : List α), (List.range M).filterMap (fun k => ys[k]?) = ys.take M := by
    intro M; induction M with
    | zero => intro _; rfl
    | succ M ih =>
      intro ys; cases ys with
      | nil => simp
      | cons y rest =>
        rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
        simpa [Function.comp_def] using ih rest
  rw [hgen N xs, List.take_of_length_le hN]

/-- Reverse translation (fixed-circuit): for any `raw : CircuitCode` with `readCircuit (V := Unit) lib raw = some c`
and any `V : Relative.Verifier`, `singleCircuitGenerator V raw` is a concrete polynomial-time
`Relative.Coherent.Generator` whose emitted circuit on every `1^q` equals `c` (and satisfies
`CircuitTableSpec (singleCircuitGenerator V raw) (fun _ => raw)`). -/
theorem singleCircuitGenerator_spec {G : Type} [Encodable G] (lib : Library G)
    (V : Relative.Verifier) (raw : CircuitCode) {c : (wires : Nat) × Program lib Unit wires}
    (hread : readCircuit (V := Unit) lib raw = some c) :
    CircuitTableSpec (singleCircuitGenerator V raw) (fun _ => raw) ∧
    ∀ q, (⟨((singleCircuitGenerator V raw).initial (List.replicate q true)).length,
      (singleCircuitGenerator V raw).circuit (List.replicate q true) lib⟩ :
        (wires : Nat) × Program lib Unit wires) = c := by
  let M := singleCircuitGenerator V raw
  rcases raw with ⟨rw', input, prepare, stages, output⟩
  have hread' := hread
  simp only [readCircuit] at hread'
  split at hread'
  · rename_i hlen_in
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hread'
    rcases hread' with ⟨bef, _, blk, hblk_ok, out, hout, _⟩
    have htags : ∀ bc ∈ stages, ∀ v, bc.2.2.2.1 = some v → v = 0 := by
      intro bc hbc v hv
      have hmem_map : ∀ {α β : Type} (rd : α → Option β) (xs : List α) (ys : List β),
          xs.mapM rd = some ys → ∀ x ∈ xs, ∃ y, rd x = some y := by
        intro α β rd xs; induction xs with
        | nil => intro _ _ _ hx; cases hx
        | cons x rest ih =>
          intro ys hy z hz
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
          rcases hy with ⟨b, hb, ys', hys', rfl⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨b, hb⟩
          · exact ih ys' hys' z hz'
      obtain ⟨_, hst⟩ := hmem_map _ stages blk hblk_ok bc hbc
      rcases bc with ⟨_, _, _, kd, _⟩; dsimp only at hv; subst hv
      simp only [readBatch] at hst; split at hst
      · simp only [bind, Option.bind_eq_some_iff] at hst
        rcases hst with ⟨_, _, _, hkd, _⟩
        simp only [readKind, Option.map_eq_some_iff] at hkd
        rcases hkd with ⟨u, hu, _⟩
        cases v with
        | zero => rfl
        | succ v =>
          have : (Encodable.decode (v + 1) : Option Unit) = none := rfl
          rw [this] at hu; cases hu
      · cases hst
    let es := circuitTableEntries (rw', input, prepare, stages, output)
    let prog := singleCircuitProgram (rw', input, prepare, stages, output)
    have hpow_ge : ∀ n : Nat, n + 1 ≤ 2 ^ n := fun _ => Nat.lt_two_pow_self
    have hsize_ge : ∀ w : Word, entriesMaxDim es + prog.length + rw' + 5 ≤ M.size w := by
      intro w
      have h1 : entriesMaxDim es + prog.length + rw' + 5 ≤ 2 ^ M.degree := hpow_ge M.degree
      have h2 : 2 ^ M.degree ≤ (w.length + 2) ^ M.degree := Nat.pow_le_pow_left (by omega) _
      exact h1.trans h2
    have hrecord_eq : ∀ (w : Word) (i j k : Nat),
        M.record w i j k = if i ≤ M.size w ∧ j ≤ M.size w ∧ k ≤ M.size w then lookupEntry i j k es else [] := by
      intro w i j k
      simp only [Generator.record]
      split
      · rename_i hijk
        simp only [Generator.table, M, singleCircuitGenerator]
        let s := (w.length + 2) ^ (entriesMaxDim es + prog.length + rw' + 4)
        have hs : entriesMaxDim es + prog.length + rw' + 5 ≤ s := hsize_ge w
        have hlen_disp : prog.length = 2 + (dispatchEntriesCode 2 es).length := by
          simp [prog, singleCircuitProgram, es]; omega
        obtain ⟨t0, ht0⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s by omega)
        change Relative.Coherent.execute prog s s
          ⟨0, [w, List.replicate i true, List.replicate j true, List.replicate k true]⟩ = _
        have hstep0 : Relative.Coherent.execute prog s s
            ⟨0, [w, List.replicate i true, List.replicate j true, List.replicate k true]⟩ =
            Relative.Coherent.execute prog s (t0 + 1)
            ⟨0, [w, List.replicate i true, List.replicate j true, List.replicate k true]⟩ :=
          congrArg (fun n => Relative.Coherent.execute prog s n _) (by omega)
        rw [hstep0, Relative.Coherent.execute]
        have hf0 : Relative.fetch prog ⟨0, [w, List.replicate i true, List.replicate j true, List.replicate k true]⟩ =
            .go ⟨2, [[.reg 1], [.reg 2], [.reg 3]]⟩ := rfl
        rw [hf0]; dsimp only
        have he0 : Relative.Jump.enter ⟨2, [[.reg 1], [.reg 2], [.reg 3]]⟩ s
            [w, List.replicate i true, List.replicate j true, List.replicate k true] [] =
            ⟨2, [List.replicate i true, List.replicate j true, List.replicate k true]⟩ := by
          simp [Relative.Jump.enter, Relative.value, Relative.Arg.eval, Relative.read,
            List.take_of_length_le (show (List.replicate i true).length ≤ s by simp; exact hijk.1),
            List.take_of_length_le (show (List.replicate j true).length ≤ s by simp; exact hijk.2.1),
            List.take_of_length_le (show (List.replicate k true).length ≤ s by simp; exact hijk.2.2)]
        rw [he0]
        exact exec_dispatchEntries prog s i j k rfl hijk.1 hijk.2.1 hijk.2.2 es 2 t0 []
          (fun m hm => by rw [Nat.add_comm 2 m]; exact List.getElem?_eq_getElem hm)
          (by omega) (by omega)
      · rfl
    have hmem_dim : ∀ (i j k : Nat) (bk : Bank), (i, j, k, bk) ∈ es →
        i ≤ entriesMaxDim es ∧ j ≤ entriesMaxDim es ∧ k ≤ entriesMaxDim es ∧
          ∀ u ∈ bk, u.length ≤ entriesMaxDim es := by
      intro i j k bk hm
      have h1 : max i (max j (max k ((bk.map List.length).foldr max 0))) ≤ entriesMaxDim es :=
        foldr_max_le' _ _ (List.mem_map_of_mem hm)
      refine ⟨(le_max_left _ _).trans h1, (le_max_left _ _).trans ((le_max_right _ _).trans h1),
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1)),
        fun u hu => (foldr_max_le' _ _ (List.mem_map_of_mem hu)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1)))⟩
    have hrec_hit : ∀ (w : Word) (i j k : Nat) (bk : Bank), (i, j, k, bk) ∈ es →
        (∀ b₁ b₂, (i, j, k, b₁) ∈ es → (i, j, k, b₂) ∈ es → b₁ = b₂) → M.record w i j k = bk := by
      intro w i j k bk hm hu
      obtain ⟨hi, hj, hk, _⟩ := hmem_dim i j k bk hm
      have hs := hsize_ge w
      rw [hrecord_eq, ite_eq_left (by omega : i ≤ M.size w ∧ j ≤ M.size w ∧ k ≤ M.size w)]
      exact lookupEntry_of_nodup i j k bk es hm hu
    have hrec_miss : ∀ (w : Word) (i j k : Nat), (∀ bk, (i, j, k, bk) ∉ es) → M.record w i j k = [] := by
      intro w i j k hn
      rw [hrecord_eq]; split
      · exact lookupEntry_eq_nil i j k es hn
      · rfl
    have hmem_es : ∀ (i j k : Nat) (bk : Bank), (i, j, k, bk) ∈ es ↔
        (i = 0 ∧ j = 0 ∧ k = 0 ∧ bk = [input, List.replicate (output.getD rw') true]) ∨
        (i, j, k, bk) ∈ gateListEntries 0 prepare ∨
        ∃ (idx : Nat) (hi : idx < stages.length), i = idx + 1 ∧
          let (wd, ab, pl, kind, gs) := stages[idx]'hi
          ((j = 0 ∧ k = 0 ∧ bk = [[true], List.replicate wd true, List.replicate ab true, [kind.isSome]]) ∨
            (i, j, k, bk) ∈ swapEntries (idx + 1) 0 pl ∨
            (i, j, k, bk) ∈ gateListEntries (idx + 1) gs) := by
      intro i j k bk
      simp only [es, circuitTableEntries, List.mem_append, List.mem_cons,
        List.mem_flatMap, Prod.mk.injEq, Prod.exists, zipIdx_zero_mem, or_assoc]
      constructor
      · rintro (h0 | hp | ⟨idx, wd, ab, pl, kind, gs, ⟨hi, hg⟩, hst⟩)
        · exact .inl h0
        · exact .inr (.inl hp)
        · refine .inr (.inr ⟨idx, hi, ?_⟩)
          rw [hg]; dsimp only
          rcases hst with ⟨rfl, rfl, rfl, rfl⟩ | hsp | hgs
          · exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
          · exact ⟨(mem_swapEntries.mp hsp).1, .inr (.inl hsp)⟩
          · exact ⟨(mem_gateListEntries.mp hgs).1, .inr (.inr hgs)⟩
      · rintro (h0 | hp | ⟨idx, hi, rfl, hbody⟩)
        · exact .inl h0
        · exact .inr (.inl hp)
        · rcases hget : stages[idx]'hi with ⟨wd, ab, pl, kind, gs⟩
          rw [hget] at hbody; dsimp only at hbody
          refine .inr (.inr ⟨idx, wd, ab, pl, kind, gs, ⟨hi, hget⟩, ?_⟩)
          rcases hbody with ⟨rfl, rfl, rfl⟩ | hsp | hgs
          · exact .inl ⟨rfl, rfl, rfl, rfl⟩
          · exact .inr (.inl hsp)
          · exact .inr (.inr hgs)
    have huniq_es : ∀ i j k b₁ b₂, (i, j, k, b₁) ∈ es → (i, j, k, b₂) ∈ es → b₁ = b₂ := by
      intro i j k b₁ b₂ h1 h2
      rw [hmem_es] at h1 h2
      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | h1 | ⟨i1, hi1, rfl, h1⟩ <;>
        rcases h2 with ⟨e1, e2, e3, rfl⟩ | h2 | ⟨i2, hi2, e1, h2⟩
      · rfl
      · have := (mem_gateListEntries.mp h2).2; rcases this with ⟨j, _, hj, _⟩; omega
      · omega
      · subst e1; subst e2; subst e3; have := (mem_gateListEntries.mp h1).2; rcases this with ⟨j, _, hj, _⟩; omega
      · obtain ⟨_, j1, hj1, ej1, c1⟩ := mem_gateListEntries.mp h1
        obtain ⟨_, j2, hj2, ej2, c2⟩ := mem_gateListEntries.mp h2
        have : j1 = j2 := by omega
        subst this
        rcases c1 with ⟨rfl, rfl⟩ | ⟨k1, hk1, rfl, rfl⟩ <;> rcases c2 with ⟨ek, rfl⟩ | ⟨k2, hk2, ek, rfl⟩
        · rfl
        · omega
        · omega
        · have : k1 = k2 := by omega
          subst this; rfl
      · subst e1; have := (mem_gateListEntries.mp h1).1; omega
      · omega
      · have := (mem_gateListEntries.mp h2).1; omega
      · have : i1 = i2 := by omega
        subst this
        rcases stages[i1]'hi1 with ⟨wd, ab, pl, kind, gs⟩; dsimp only at h1 h2
        rcases h1 with ⟨rfl, rfl, rfl⟩ | h1 | h1 <;> rcases h2 with ⟨ej, ek, rfl⟩ | h2 | h2
        · rfl
        · rcases (mem_swapEntries.mp h2).2.2 with ⟨k, _, hk, _⟩; omega
        · rcases (mem_gateListEntries.mp h2).2 with ⟨j, _, hj, _⟩; omega
        · subst ej; subst ek; rcases (mem_swapEntries.mp h1).2.2 with ⟨k, _, hk, _⟩; omega
        · rcases (mem_swapEntries.mp h1).2.2 with ⟨k1, hk1, rfl, rfl⟩
          rcases (mem_swapEntries.mp h2).2.2 with ⟨k2, hk2, ek, rfl⟩
          have : k1 = k2 := by omega
          subst this; rfl
        · have h := (mem_swapEntries.mp h1).2.1; subst h; rcases (mem_gateListEntries.mp h2).2 with ⟨j, _, hj, _⟩; omega
        · subst ej; subst ek; rcases (mem_gateListEntries.mp h1).2 with ⟨j, _, hj, _⟩; omega
        · have h := (mem_swapEntries.mp h2).2.1; subst h; rcases (mem_gateListEntries.mp h1).2 with ⟨j, _, hj, _⟩; omega
        · obtain ⟨_, j1, hj1, ej1, c1⟩ := mem_gateListEntries.mp h1
          obtain ⟨_, j2, hj2, ej2, c2⟩ := mem_gateListEntries.mp h2
          have : j1 = j2 := by omega
          subst this
          rcases c1 with ⟨rfl, rfl⟩ | ⟨k1, hk1, rfl, rfl⟩ <;> rcases c2 with ⟨ek, rfl⟩ | ⟨k2, hk2, ek, rfl⟩
          · rfl
          · omega
          · omega
          · have : k1 = k2 := by omega
            subst this; rfl
    have hswaps_ok : ∀ (w : Word) (i j : Nat) (sw : WireCode),
        (∀ (k : Nat) (hk : k < sw.length),
          (i, j, k + 1, [[true], List.replicate (sw[k]'hk).1 true, List.replicate (sw[k]'hk).2 true]) ∈ es) →
        (∀ (k : Nat) (bk : Bank), (i, j, k + 1, bk) ∈ es → k < sw.length) →
        M.swaps w i j = sw := by
      intro w i j sw hhit hbd
      have hlen_sw : sw.length ≤ M.size w := by
        cases hsw : sw with
        | nil => simp
        | cons _ _ =>
          have hlast : sw.length - 1 < sw.length := by rw [hsw]; simp
          have hd := (hmem_dim _ _ _ _ (hhit _ hlast)).2.2.1
          simp only [hsw, List.length_cons, Nat.add_sub_cancel] at hd
          have hs := hsize_ge w
          simp only [List.length_cons] at *; omega
      refine filterMap_range_eq_list (M.size w) sw hlen_sw _ fun k hk => ?_
      by_cases hks : k < sw.length
      · have hrec := hrec_hit w i j (k + 1) _ (hhit k hks) (huniq_es _ _ _)
        have hdim := (hmem_dim _ _ _ _ (hhit k hks)).2.2.2
        have hs := hsize_ge w
        have h1 : (sw[k]'hks).1 ≤ M.size w := by
          have := hdim (List.replicate (sw[k]'hks).1 true) (by simp); simpa using this.trans (by omega)
        have h2 : (sw[k]'hks).2 ≤ M.size w := by
          have := hdim (List.replicate (sw[k]'hks).2 true) (by simp); simpa using this.trans (by omega)
        simp [hrec, Generator.enabled, Generator.field, Relative.read, min_eq_left h1, min_eq_left h2,
          List.getElem?_eq_getElem hks]
      · have hrec := hrec_miss w i j (k + 1) (fun bk hb => hks (hbd k bk hb))
        simp [hrec, Generator.enabled, Relative.read, List.getElem?_eq_none (Nat.le_of_not_lt hks)]
    have hgs_ok : ∀ (w : Word) (i : Nat) (gs : List GateCode),
        (∀ (j k : Nat) (bk : Bank), (i, j + 1, k, bk) ∈ es ↔ (i, j + 1, k, bk) ∈ gateListEntries i gs) →
        (List.range (M.size w)).filterMap (fun j =>
          let data := M.record w i (j + 1) 0
          if Generator.enabled data then some (M.field w data 1, M.swaps w i (j + 1)) else none) = gs := by
      intro w i gs hiff
      have hlen_gs : gs.length ≤ M.size w := by
        cases hgs : gs with
        | nil => simp
        | cons _ _ =>
          have hlast : gs.length - 1 < gs.length := by rw [hgs]; simp
          have hm : (i, gs.length - 1 + 1, 0, [[true], List.replicate (gs[gs.length - 1]'hlast).1 true]) ∈ es :=
            (hiff _ 0 _).mpr (mem_gateListEntries.mpr ⟨rfl, gs.length - 1, hlast, rfl, .inl ⟨rfl, rfl⟩⟩)
          have hd := (hmem_dim _ _ _ _ hm).2.1
          simp only [hgs, List.length_cons, Nat.add_sub_cancel] at hd
          have hs := hsize_ge w
          simp only [List.length_cons] at *; omega
      refine filterMap_range_eq_list (M.size w) gs hlen_gs _ fun j hj => ?_
      by_cases hjg : j < gs.length
      · have hm : (i, j + 1, 0, [[true], List.replicate (gs[j]'hjg).1 true]) ∈ es :=
          (hiff j 0 _).mpr (mem_gateListEntries.mpr ⟨rfl, j, hjg, rfl, .inl ⟨rfl, rfl⟩⟩)
        have hrec := hrec_hit w i (j + 1) 0 _ hm (huniq_es _ _ _)
        have h1 : (gs[j]'hjg).1 ≤ M.size w := by
          have hd := (hmem_dim _ _ _ _ hm).2.2.2 (List.replicate (gs[j]'hjg).1 true) (by simp)
          have hs := hsize_ge w
          simpa using hd.trans (by omega)
        have hsw := hswaps_ok w i (j + 1) (gs[j]'hjg).2
          (fun k hk => (hiff j (k + 1) _).mpr (mem_gateListEntries.mpr ⟨rfl, j, hjg, rfl, .inr ⟨k, hk, rfl, rfl⟩⟩))
          (fun k bk hb => by
            obtain ⟨_, j', hj', ej, c | ⟨k', hk', ek, _⟩⟩ := mem_gateListEntries.mp ((hiff j (k + 1) bk).mp hb)
            · omega
            · have : j' = j := by omega
              subst this; omega)
        simp [hrec, Generator.enabled, Generator.field, Relative.read, min_eq_left h1, hsw,
          List.getElem?_eq_getElem hjg]
      · have hrec := hrec_miss w i (j + 1) 0 fun bk hb => by
          obtain ⟨_, j', hj', ej, _⟩ := mem_gateListEntries.mp ((hiff j 0 bk).mp hb); omega
        simp [hrec, Generator.enabled, Relative.read, List.getElem?_eq_none (Nat.le_of_not_lt hjg)]
    have hcts : CircuitTableSpec M (fun _ => (rw', input, prepare, stages, output)) := by
      refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
      · let w := List.replicate q true
        have hm0 : (0, 0, 0, [input, List.replicate (output.getD rw') true]) ∈ es :=
          (hmem_es 0 0 0 _).mpr (.inl ⟨rfl, rfl, rfl, rfl⟩)
        have hrec0 := hrec_hit w 0 0 0 _ hm0 (huniq_es _ _ _)
        have hs := hsize_ge w
        have hdim0 := (hmem_dim _ _ _ _ hm0).2.2.2
        have hlen_i : input.length ≤ M.size w := (hdim0 input (by simp)).trans (by omega)
        have hlen_o : output.getD rw' ≤ M.size w := by
          have := hdim0 (List.replicate (output.getD rw') true) (by simp); simpa using this.trans (by omega)
        have hout_match : (if output.getD rw' < rw' then some (output.getD rw') else none) = output := by
          cases output with
          | none => simp
          | some o =>
            simp only [readOutput] at hout; split at hout
            · rename_i ho; simp [ho]
            · cases hout
        dsimp only [w] at hrec0 hlen_i hlen_o ⊢
        simp [Generator.initial, Generator.field, Relative.read, hrec0,
          List.take_of_length_le hlen_i, min_eq_left hlen_o, hout_match]
      · refine hgs_ok (List.replicate q true) 0 prepare fun j k bk => ?_
        rw [hmem_es]; constructor
        · rintro (⟨_, e, _⟩ | hp | ⟨_, _, e, _⟩)
          · omega
          · exact hp
          · omega
        · exact fun hp => .inr (.inl hp)
      · let w := List.replicate q true
        have hlen_st : stages.length ≤ M.size w := by
          cases hst : stages with
          | nil => simp
          | cons _ _ =>
            have hlast : stages.length - 1 < stages.length := by rw [hst]; simp
            rcases hgl : stages[stages.length - 1]'hlast with ⟨wd, ab, pl, kind, gs⟩
            have hm : (stages.length - 1 + 1, 0, 0, [[true], List.replicate wd true, List.replicate ab true, [kind.isSome]]) ∈ es :=
              (hmem_es _ _ _ _).mpr (.inr (.inr ⟨stages.length - 1, hlast, rfl, by rw [hgl]; exact .inl ⟨rfl, rfl, rfl⟩⟩))
            have hd := (hmem_dim _ _ _ _ hm).1
            simp only [hst, List.length_cons, Nat.add_sub_cancel] at hd
            have hs := hsize_ge w
            simp only [List.length_cons] at *; omega
        refine filterMap_range_eq_list (M.size w) stages hlen_st _ fun i hi => ?_
        by_cases his : i < stages.length
        · rcases hgi : stages[i]'his with ⟨wd, ab, pl, kind, gs⟩
          have hm : (i + 1, 0, 0, [[true], List.replicate wd true, List.replicate ab true, [kind.isSome]]) ∈ es :=
            (hmem_es _ _ _ _).mpr (.inr (.inr ⟨i, his, rfl, by rw [hgi]; exact .inl ⟨rfl, rfl, rfl⟩⟩))
          have hrec := hrec_hit w (i + 1) 0 0 _ hm (huniq_es _ _ _)
          have hs := hsize_ge w
          have hdim := (hmem_dim _ _ _ _ hm).2.2.2
          have hwd : wd ≤ M.size w := by
            have := hdim (List.replicate wd true) (by simp); simpa using this.trans (by omega)
          have hab : ab ≤ M.size w := by
            have := hdim (List.replicate ab true) (by simp); simpa using this.trans (by omega)
          have hsw := hswaps_ok w (i + 1) 0 pl
            (fun k hk => (hmem_es _ _ _ _).mpr (.inr (.inr ⟨i, his, rfl, by
              rw [hgi]; exact .inr (.inl (mem_swapEntries.mpr ⟨rfl, rfl, k, hk, rfl, rfl⟩))⟩)))
            (fun k bk hb => by
              rw [hmem_es] at hb
              rcases hb with ⟨e, _⟩ | hp | ⟨idx, hidx, ei, hb⟩
              · omega
              · have := (mem_gateListEntries.mp hp).1; omega
              · have : idx = i := by omega
                subst this
                rw [hgi] at hb
                rcases hb with ⟨_, e, _⟩ | hsp | hgs
                · omega
                · rcases (mem_swapEntries.mp hsp).2.2 with ⟨k', hk', ek, _⟩; omega
                · rcases (mem_gateListEntries.mp hgs).2 with ⟨j', _, ej, _⟩; omega)
          have hgs := hgs_ok w (i + 1) gs fun j k bk => by
            rw [hmem_es]; constructor
            · rintro (⟨e, _⟩ | hp | ⟨idx, hidx, ei, hb⟩)
              · omega
              · have := (mem_gateListEntries.mp hp).1; omega
              · have : idx = i := by omega
                subst this
                rw [hgi] at hb
                rcases hb with ⟨e, _⟩ | hsp | hgs'
                · omega
                · have := (mem_swapEntries.mp hsp).2.1; omega
                · exact hgs'
            · exact fun hb => .inr (.inr ⟨i, his, rfl, by rw [hgi]; exact .inr (.inr hb)⟩)
          have hkd : (if kind.isSome = true then some 0 else none) = kind := by
            cases hk : kind with
            | none => rfl
            | some v =>
              have hv := htags (wd, ab, pl, kind, gs) (by rw [← hgi]; exact List.getElem_mem _) v hk
              subst hv; rfl
          dsimp only [w] at hrec hwd hab hsw hgs
          simp [Generator.enabled, Generator.field, Relative.read] at hgs
          simp [hrec, Generator.enabled, Generator.field, Relative.read, min_eq_left hwd,
            min_eq_left hab, hsw, hkd, List.getElem?_eq_getElem his, hgi, hgs]
        · have hrec := hrec_miss w (i + 1) 0 0 fun bk hb => by
            rw [hmem_es] at hb
            rcases hb with ⟨e, _⟩ | hp | ⟨idx, hidx, ei, _⟩
            · omega
            · have := (mem_gateListEntries.mp hp).1; omega
            · omega
          dsimp only [w] at hrec
          simp [hrec, Generator.enabled, Relative.read, List.getElem?_eq_none (Nat.le_of_not_lt his)]
    exact ⟨hcts, fun q => hcts.toGenerator_spec lib q hread⟩
  · cases hread'

end ReverseUniformToRelative

end NPOracle.OracleDiagonal.QuantumTranslate
