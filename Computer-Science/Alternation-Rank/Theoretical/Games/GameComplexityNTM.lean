import Theoretical.Rank.RankBranchCompile
import Theoretical.Machines.SAT.RawSATBatchTimedReply

/-! Two reusable nondeterministic TM₂ combinators:
1. `ntime_precompose_pow2`: precompose an `NTIME₂ (2 ^ e)` machine with a
   deterministic `Verifier` outputting `unary e ++ y`, using a little-endian
   binary countdown stack for exact step-cutoff preservation (G2/G4).
2. `nexp_of_poly_verifier`: guess an arbitrary bitstring witness, frame it with
   the input, and run a polynomial-time `Generator` verifier (G4). -/

namespace NPOracle.GameComplexity

open Turing StateTransition Polynomial ThresholdEncoding SATQueryCertificate
open NondeterministicTime TodaExistential.Timed

private def leVal : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * leVal bs

private theorem leVal_pow (k : Nat) : leVal (List.replicate k false ++ [true]) = 2 ^ k := by
  induction k with
  | zero => simp [leVal]
  | succ k ih => simp [List.replicate_succ, leVal, ih, pow_succ']

private theorem leVal_append_replicate_true (k : Nat) (b : List Bool) :
    leVal (List.replicate k true ++ b) + 1 = 2 ^ k * (leVal b + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, leVal, ↓reduceIte, pow_succ']
    linarith

private theorem leVal_dec_spec (k : Nat) (rest : List Bool) :
    leVal (List.replicate k false ++ true :: rest) =
      leVal (List.replicate k true ++ false :: rest) + 1 := by
  have h1 : leVal (List.replicate k false ++ true :: rest) = 2 ^ k * (1 + 2 * leVal rest) := by
    induction k with
    | zero => simp [leVal]
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, leVal, Bool.false_eq_true, ↓reduceIte,
        zero_add, ih, pow_succ']
      ring
  have h2 := leVal_append_replicate_true k (false :: rest)
  simp only [leVal, Bool.false_eq_true, ↓reduceIte, zero_add] at h2
  rw [h1]; linarith

private inductive AuxS where | buf | clk | clkBuf deriving DecidableEq
private instance : Fintype AuxS := Fintype.ofList [.buf, .clk, .clkBuf] (by intro s; cases s <;> simp)

private abbrev PCAlpha (A : Verifier) (M : Machine) : A.tm.K ⊕ M.base.K ⊕ AuxS → Type
  | .inl k => A.tm.Γ k
  | .inr (.inl k) => M.base.Γ k
  | .inr (.inr _) => Bool

private def liftStmtA (A : Verifier) (M : Machine) :
    TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ →
    TM2.Stmt (PCAlpha A M) (A.tm.Λ ⊕ Fin 3 ⊕ M.base.Λ × Fin 3) (A.tm.σ ⊕ M.base.σ × Option Bool)
  | .push k f q => .push (.inl k) (fun | .inl r => f r | _ => f A.tm.initialState) (liftStmtA A M q)
  | .peek k f q => .peek (.inl k) (fun | .inl r, b => .inl (f r b) | _, _ => .inl A.tm.initialState) (liftStmtA A M q)
  | .pop k f q => .pop (.inl k) (fun | .inl r, b => .inl (f r b) | _, _ => .inl A.tm.initialState) (liftStmtA A M q)
  | .load f q => .load (fun | .inl r => .inl (f r) | _ => .inl A.tm.initialState) (liftStmtA A M q)
  | .branch f p q => .branch (fun | .inl r => f r | _ => false) (liftStmtA A M p) (liftStmtA A M q)
  | .goto f => .goto fun | .inl r => .inl (f r) | _ => .inl A.tm.main
  | .halt => .push (.inr (.inr .clk)) (fun _ => true)
      (.load (fun _ => .inr (M.base.initialState, none)) (.goto fun _ => .inr (.inl 0)))

private def liftStmtM (A : Verifier) (M : Machine) :
    TM2.Stmt M.base.Γ M.base.Λ M.base.σ →
    TM2.Stmt (PCAlpha A M) (A.tm.Λ ⊕ Fin 3 ⊕ M.base.Λ × Fin 3) (A.tm.σ ⊕ M.base.σ × Option Bool)
  | .push k f q => .push (.inr (.inl k)) (fun | .inr (r, _) => f r | _ => f M.base.initialState) (liftStmtM A M q)
  | .peek k f q => .peek (.inr (.inl k)) (fun | .inr (r, _), b => .inr (f r b, some true) | _, _ => .inr (M.base.initialState, some true)) (liftStmtM A M q)
  | .pop k f q => .pop (.inr (.inl k)) (fun | .inr (r, _), b => .inr (f r b, some true) | _, _ => .inr (M.base.initialState, some true)) (liftStmtM A M q)
  | .load f q => .load (fun | .inr (r, _) => .inr (f r, some true) | _ => .inr (M.base.initialState, some true)) (liftStmtM A M q)
  | .branch f p q => .branch (fun | .inr (r, _) => f r | _ => false) (liftStmtM A M p) (liftStmtM A M q)
  | .goto f => .goto fun | .inr (r, _) => .inr (.inr (f r, 0)) | _ => .inr (.inr (M.base.main, 0))
  | .halt => .halt

private def mkPCStack (A : Verifier) (M : Machine)
    (sA : ∀ k, List (A.tm.Γ k)) (sM : ∀ k, List (M.base.Γ k)) (buf clk cb : List Bool) :
    ∀ k : A.tm.K ⊕ M.base.K ⊕ AuxS, List (PCAlpha A M k)
  | .inl k => sA k
  | .inr (.inl k) => sM k
  | .inr (.inr .buf) => buf
  | .inr (.inr .clk) => clk
  | .inr (.inr .clkBuf) => cb

private theorem mkPCStack_update_inl {A : Verifier} {M : Machine}
    [DecidableEq (A.tm.K ⊕ M.base.K ⊕ AuxS)] [DecidableEq A.tm.K]
    (sA : ∀ k, List (A.tm.Γ k)) (sM : ∀ k, List (M.base.Γ k)) (buf clk cb : List Bool)
    (k : A.tm.K) (v : List (A.tm.Γ k)) :
    Function.update (mkPCStack A M sA sM buf clk cb) (.inl k) v =
      mkPCStack A M (Function.update sA k v) sM buf clk cb := by
  funext x; rcases x with x | x | x
  · by_cases h : x = k
    · subst h; simp [mkPCStack, Function.update]
    · simp [mkPCStack, Function.update, h]
  · simp [mkPCStack, Function.update]
  · cases x <;> simp [mkPCStack, Function.update]

private theorem mkPCStack_update_inr_inl {A : Verifier} {M : Machine}
    [DecidableEq (A.tm.K ⊕ M.base.K ⊕ AuxS)] [DecidableEq M.base.K]
    (sA : ∀ k, List (A.tm.Γ k)) (sM : ∀ k, List (M.base.Γ k)) (buf clk cb : List Bool)
    (k : M.base.K) (v : List (M.base.Γ k)) :
    Function.update (mkPCStack A M sA sM buf clk cb) (.inr (.inl k)) v =
      mkPCStack A M sA (Function.update sM k v) buf clk cb := by
  funext x; rcases x with x | x | x
  · simp [mkPCStack, Function.update]
  · by_cases h : x = k
    · subst h; simp [mkPCStack, Function.update]
    · simp [mkPCStack, Function.update, h]
  · cases x <;> simp [mkPCStack, Function.update]

private theorem mkPCStack_update_aux {A : Verifier} {M : Machine}
    [DecidableEq (A.tm.K ⊕ M.base.K ⊕ AuxS)]
    (sA : ∀ k, List (A.tm.Γ k)) (sM : ∀ k, List (M.base.Γ k)) (buf clk cb v : List Bool) :
    Function.update (mkPCStack A M sA sM buf clk cb) (.inr (.inr .buf)) v = mkPCStack A M sA sM v clk cb ∧
    Function.update (mkPCStack A M sA sM buf clk cb) (.inr (.inr .clk)) v = mkPCStack A M sA sM buf v cb ∧
    Function.update (mkPCStack A M sA sM buf clk cb) (.inr (.inr .clkBuf)) v = mkPCStack A M sA sM buf clk v := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext x; rcases x with x | x | x <;> [simp [mkPCStack, Function.update]; simp [mkPCStack, Function.update]; (cases x <;> simp [mkPCStack, Function.update])])

private def embPCA (A : Verifier) (M : Machine) (c : A.tm.Cfg) :
    TM2.Cfg (PCAlpha A M) (A.tm.Λ ⊕ Fin 3 ⊕ M.base.Λ × Fin 3) (A.tm.σ ⊕ M.base.σ × Option Bool) :=
  ⟨some (c.l.elim (.inr (.inl 0)) .inl),
    match c.l with | none => .inr (M.base.initialState, none) | some _ => .inl c.var,
    mkPCStack A M c.stk (fun _ => []) [] (match c.l with | none => [true] | some _ => []) []⟩

private def embPCM (A : Verifier) (M : Machine) (ph : Fin 3) (clk cb : List Bool) (c : M.Config) :
    TM2.Cfg (PCAlpha A M) (A.tm.Λ ⊕ Fin 3 ⊕ M.base.Λ × Fin 3) (A.tm.σ ⊕ M.base.σ × Option Bool) :=
  ⟨c.l.map (fun l => .inr (.inr (l, ph))), .inr (c.var, some true), mkPCStack A M (fun _ => []) c.stk [] clk cb⟩

private theorem liftStmtA_aux (A : Verifier) (M : Machine) [DecidableEq (A.tm.K ⊕ M.base.K ⊕ AuxS)]
    [DecidableEq A.tm.K] (q : TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ) (r : A.tm.σ) (stk : ∀ k, List (A.tm.Γ k)) :
    TM2.stepAux (liftStmtA A M q) (.inl r) (mkPCStack A M stk (fun _ => []) [] [] []) =
      embPCA A M (TM2.stepAux q r stk) := by
  induction q generalizing r stk with
  | push k f q ih => simp only [liftStmtA, TM2.stepAux, mkPCStack, mkPCStack_update_inl]; exact ih _ _
  | peek k f q ih => simp only [liftStmtA, TM2.stepAux, mkPCStack]; exact ih _ _
  | pop k f q ih => simp only [liftStmtA, TM2.stepAux, mkPCStack, mkPCStack_update_inl]; exact ih _ _
  | load f q ih => simp only [liftStmtA, TM2.stepAux]; exact ih _ _
  | branch f p q ihp ihq =>
    simp only [liftStmtA, TM2.stepAux]
    cases f r <;> [exact ihq _ _; exact ihp _ _]
  | goto f => rfl
  | halt =>
    simp only [liftStmtA, TM2.stepAux, embPCA, Option.elim_none, mkPCStack,
      (mkPCStack_update_aux ..).2.1]

private theorem liftStmtM_aux (A : Verifier) (M : Machine) [DecidableEq (A.tm.K ⊕ M.base.K ⊕ AuxS)]
    [DecidableEq M.base.K] (q : TM2.Stmt M.base.Γ M.base.Λ M.base.σ) (r : M.base.σ) (stk : ∀ k, List (M.base.Γ k)) (clk : List Bool) :
    TM2.stepAux (liftStmtM A M q) (.inr (r, some true)) (mkPCStack A M (fun _ => []) stk [] clk []) =
      embPCM A M 0 clk [] (TM2.stepAux q r stk) := by
  induction q generalizing r stk with
  | push k f q ih => simp only [liftStmtM, TM2.stepAux, mkPCStack, mkPCStack_update_inr_inl]; exact ih _ _
  | peek k f q ih => simp only [liftStmtM, TM2.stepAux, mkPCStack]; exact ih _ _
  | pop k f q ih => simp only [liftStmtM, TM2.stepAux, mkPCStack, mkPCStack_update_inr_inl]; exact ih _ _
  | load f q ih => simp only [liftStmtM, TM2.stepAux]; exact ih _ _
  | branch f p q ihp ihq =>
    simp only [liftStmtM, TM2.stepAux]
    cases f r <;> [exact ihq _ _; exact ihp _ _]
  | goto f => rfl
  | halt => rfl

private def pcInstr (A : Verifier) (M : Machine) (ch : M.Choice) :
    A.tm.Λ ⊕ Fin 3 ⊕ M.base.Λ × Fin 3 →
    TM2.Stmt (PCAlpha A M) (A.tm.Λ ⊕ Fin 3 ⊕ M.base.Λ × Fin 3) (A.tm.σ ⊕ M.base.σ × Option Bool)
  | .inl l => liftStmtA A M (A.tm.m l)
  | .inr (.inl ⟨0, _⟩) =>
    .pop (.inl A.tm.k₁) (fun _ b => .inr (M.base.initialState, b.map A.output))
      (.branch (fun | .inr (_, some true) => true | _ => false)
        (.push (.inr (.inr .clk)) (fun _ => false)
          (.load (fun _ => .inr (M.base.initialState, none)) (.goto fun _ => .inr (.inl 0))))
        (.load (fun _ => .inr (M.base.initialState, none)) (.goto fun _ => .inr (.inl 1))))
  | .inr (.inl ⟨1, _⟩) =>
    .pop (.inl A.tm.k₁) (fun _ b => .inr (M.base.initialState, b.map A.output))
      (.branch (fun | .inr (_, some _) => true | _ => false)
        (.push (.inr (.inr .buf)) (fun | .inr (_, some b) => b | _ => false)
          (.load (fun _ => .inr (M.base.initialState, none)) (.goto fun _ => .inr (.inl 1))))
        (.load (fun _ => .inr (M.base.initialState, none)) (.goto fun _ => .inr (.inl 2))))
  | .inr (.inl ⟨_ + 2, _⟩) =>
    .pop (.inr (.inr .buf)) (fun _ b => .inr (M.base.initialState, b))
      (.branch (fun | .inr (_, some _) => true | _ => false)
        (.push (.inr (.inl M.base.k₀)) (fun | .inr (_, some b) => M.inputAlphabet.symm b | _ => M.inputAlphabet.symm false)
          (.load (fun _ => .inr (M.base.initialState, none)) (.goto fun _ => .inr (.inl 2))))
        (.load (fun _ => .inr (M.base.initialState, some true)) (.goto fun _ => .inr (.inr (M.base.main, 0)))))
  | .inr (.inr (l, ⟨0, _⟩)) =>
    .pop (.inr (.inr .clk)) (fun | .inr (m, _), b => .inr (m, b) | _, b => .inr (M.base.initialState, b))
      (.branch (fun | .inr (_, some false) => true | _ => false)
        (.push (.inr (.inr .clkBuf)) (fun _ => true)
          (.load (fun | .inr (m, _) => .inr (m, some true) | _ => .inr (M.base.initialState, some true)) (.goto fun _ => .inr (.inr (l, 0)))))
        (.branch (fun | .inr (_, some true) => true | _ => false)
          (.push (.inr (.inr .clkBuf)) (fun _ => false)
            (.load (fun | .inr (m, _) => .inr (m, some true) | _ => .inr (M.base.initialState, some true)) (.goto fun _ => .inr (.inr (l, 1)))))
          (.load (fun _ => .inr (M.base.initialState, none)) .halt)))
  | .inr (.inr (l, ⟨1, _⟩)) =>
    .pop (.inr (.inr .clkBuf)) (fun | .inr (m, _), b => .inr (m, b) | _, b => .inr (M.base.initialState, b))
      (.branch (fun | .inr (_, some _) => true | _ => false)
        (.push (.inr (.inr .clk)) (fun | .inr (_, some b) => b | _ => false)
          (.load (fun | .inr (m, _) => .inr (m, some true) | _ => .inr (M.base.initialState, some true)) (.goto fun _ => .inr (.inr (l, 1)))))
        (.load (fun | .inr (m, _) => .inr (m, some true) | _ => .inr (M.base.initialState, some true)) (.goto fun _ => .inr (.inr (l, 2)))))
  | .inr (.inr (l, ⟨_ + 2, _⟩)) => liftStmtM A M (M.instructions ch l)

noncomputable section

private def pcMachine (A : Verifier) (M : Machine) (c0 : M.Choice) : Machine :=
  letI := A.tm.kFin; letI := A.tm.ΛFin; letI := A.tm.σFin
  letI := M.base.kFin; letI := M.base.ΛFin; letI := M.base.σFin
  letI := A.tm.kDecidableEq; letI := M.base.kDecidableEq
  { base := {
      K := A.tm.K ⊕ M.base.K ⊕ AuxS
      Γ := PCAlpha A M
      Λ := A.tm.Λ ⊕ Fin 3 ⊕ M.base.Λ × Fin 3
      σ := A.tm.σ ⊕ M.base.σ × Option Bool
      k₀ := .inl A.tm.k₀, k₁ := .inr (.inl M.base.k₁)
      main := .inl A.tm.main, initialState := .inl A.tm.initialState
      Γk₀Fin := A.tm.Γk₀Fin, m := pcInstr A M c0 }
    workAlphabets := fun
      | .inl k => letI := A.symbolEq k; Fintype.ofList (A.symbolEnum k).entries (A.symbolEnum k).complete
      | .inr (.inl k) => M.workAlphabets k
      | .inr (.inr _) => inferInstance
    inputAlphabet := A.input, Choice := M.Choice, choiceFinite := M.choiceFinite
    instructions := pcInstr A M
    accept := fun | .inr (m, some true) => M.accept m | _ => false }

theorem ntime_precompose_pow2 (A : Verifier) (M : Machine) [Nonempty M.Choice] :
    ∃ N : Machine, ∀ (x y : List Bool) (e tA : Nat),
      Nonempty (EvalsToInTime A.tm.step (initList A.tm (x.map A.input.symm))
        (some (haltList A.tm ((unary e ++ y).map A.output.symm))) tA) →
      (M.acceptsWithin y (2 ^ e) →
        N.acceptsWithin x (tA + e + 2 * y.length + 5 + (2 * e + 5) * 2 ^ e)) ∧
      (∀ tN : Nat, N.acceptsWithin x tN → M.acceptsWithin y (2 ^ e)) := by
  let c0 : M.Choice := Classical.choice inferInstance
  let N := pcMachine A M c0
  have := A.tm.kDecidableEq; have := M.base.kDecidableEq
  let aOut (xs : List Bool) (k : A.tm.K) : List (A.tm.Γ k) := if h : k = A.tm.k₁ then h ▸ xs.map A.output.symm else []
  let mIn (xs : List Bool) (k : M.base.K) : List (M.base.Γ k) := if h : k = M.base.k₀ then h ▸ xs.map M.inputAlphabet.symm else []
  let st (ph : Fin 3) (ao mi buf clk : List Bool) : N.Config :=
    ⟨some (.inr (.inl ph)), .inr (M.base.initialState, none), mkPCStack A M (aOut ao) (mIn mi) buf clk []⟩
  have hupdAux := fun sA sM b c cb v => mkPCStack_update_aux (A := A) (M := M) sA sM b c cb v
  have haOut_upd : ∀ xs, Function.update (aOut xs) A.tm.k₁ ((aOut xs A.tm.k₁).tail) = aOut xs.tail := fun xs => by
    funext k; by_cases h : k = A.tm.k₁
    · subst h; cases xs <;> simp [aOut]
    · simp [aOut, h]
  have hmIn_upd : ∀ xs b, Function.update (mIn xs) M.base.k₀ (M.inputAlphabet.symm b :: mIn xs M.base.k₀) = mIn (b :: xs) := fun xs b => by
    funext k; by_cases h : k = M.base.k₀
    · subst h; simp [mIn]
    · simp [mIn, h]
  have hInit : ∀ e y clk, Segment.Forced N (st 0 (unary e ++ y) [] [] clk)
      (st 1 y [] [] (List.replicate e false ++ clk)) (e + 1) := by
    intro e; induction e with
    | zero =>
      intro y clk; refine Segment.Forced.one c0 fun _ => ?_
      simp [Machine.step, TM2.step, st, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack, aOut, unary]
      funext k; rcases k with k | k | k
      · by_cases h : k = A.tm.k₁ <;> [ (subst h; simp [mkPCStack, Function.update]); simp [mkPCStack, Function.update, h] ]
      · simp [mkPCStack, Function.update]
      · cases k <;> simp [mkPCStack, Function.update]
    | succ e ih =>
      intro y clk
      have h1 : Segment.Forced N (st 0 (unary (e + 1) ++ y) [] [] clk)
          (st 0 (unary e ++ y) [] [] (false :: clk)) 1 := by
        refine Segment.Forced.one c0 fun _ => ?_
        simp [Machine.step, TM2.step, st, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack, aOut, unary, List.replicate_succ]
        funext k; rcases k with k | k | k
        · by_cases h : k = A.tm.k₁ <;> [ (subst h; simp [mkPCStack, Function.update]); simp [mkPCStack, Function.update, h] ]
        · simp [mkPCStack, Function.update]
        · cases k <;> simp [mkPCStack, Function.update]
      simpa [List.replicate_succ', List.append_assoc, Nat.add_comm 1] using h1.join (ih y (false :: clk))
  have hRev : ∀ y buf clk, Segment.Forced N (st 1 y [] buf clk)
      (st 2 [] [] (y.reverse ++ buf) clk) (y.length + 1) := by
    intro y; induction y with
    | nil =>
      intro buf clk; refine Segment.Forced.one c0 fun _ => ?_
      simp [Machine.step, TM2.step, st, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack, aOut]
      funext k; rcases k with k | k | k
      · by_cases h : k = A.tm.k₁ <;> [ (subst h; simp [mkPCStack, Function.update]); simp [mkPCStack, Function.update, h] ]
      · simp [mkPCStack, Function.update]
      · cases k <;> simp [mkPCStack, Function.update]
    | cons b y ih =>
      intro buf clk
      have h1 : Segment.Forced N (st 1 (b :: y) [] buf clk) (st 1 y [] (b :: buf) clk) 1 := by
        refine Segment.Forced.one c0 fun _ => ?_
        simp [Machine.step, TM2.step, st, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack, aOut]
        funext k; rcases k with k | k | k
        · by_cases h : k = A.tm.k₁ <;> [ (subst h; simp [mkPCStack, Function.update]); simp [mkPCStack, Function.update, h] ]
        · simp [mkPCStack, Function.update]
        · cases k <;> simp [mkPCStack, Function.update]
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h1.join (ih (b :: buf) clk)
  have hCopy : ∀ buf dst clk, Segment.Forced N (st 2 [] dst buf clk)
      (embPCM A M 0 clk [] (M.start (buf.reverse ++ dst))) (buf.length + 1) := by
    intro buf; induction buf with
    | nil =>
      intro dst clk; refine Segment.Forced.one c0 fun _ => ?_
      simp [Machine.step, TM2.step, st, embPCM, Machine.start, initList, N, pcMachine, pcInstr,
        TM2.stepAux, mkPCStack]
      funext k; rcases k with k | k | k
      · by_cases h : k = A.tm.k₁ <;> [ (subst h; simp [mkPCStack, Function.update, aOut]); simp [mkPCStack, Function.update, aOut, h] ]
      · by_cases h : k = M.base.k₀ <;> [ (subst h; simp [mkPCStack, Function.update, mIn]); simp [mkPCStack, Function.update, mIn, h] ]
      · cases k <;> simp [mkPCStack, Function.update]
    | cons b buf ih =>
      intro dst clk
      have h1 : Segment.Forced N (st 2 [] dst (b :: buf) clk) (st 2 [] (b :: dst) buf clk) 1 := by
        refine Segment.Forced.one c0 fun _ => ?_
        simp [Machine.step, TM2.step, st, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack]
        funext k; rcases k with k | k | k
        · simp [mkPCStack, Function.update]
        · by_cases h : k = M.base.k₀ <;> [ (subst h; simp [mkPCStack, Function.update, mIn]); simp [mkPCStack, Function.update, mIn, h] ]
        · cases k <;> simp [mkPCStack, Function.update]
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h1.join (ih (b :: dst) clk)
  have hRew : ∀ (l : M.base.Λ) (r : M.base.σ) (stk : ∀ k, List (M.base.Γ k)) (cb clk : List Bool),
      Segment.Forced N (embPCM A M 1 clk cb ⟨some l, r, stk⟩) (embPCM A M 2 (cb.reverse ++ clk) [] ⟨some l, r, stk⟩) (cb.length + 1) := by
    intro l r stk cb; induction cb with
    | nil =>
      intro clk; refine Segment.Forced.one c0 fun _ => ?_
      simp [Machine.step, TM2.step, embPCM, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack]
      funext k; rcases k with k | k | k <;> [simp [mkPCStack, Function.update]; simp [mkPCStack, Function.update]; (cases k <;> simp [mkPCStack, Function.update])]
    | cons b cb ih =>
      intro clk
      have h1 : Segment.Forced N (embPCM A M 1 clk (b :: cb) ⟨some l, r, stk⟩)
          (embPCM A M 1 (b :: clk) cb ⟨some l, r, stk⟩) 1 := by
        refine Segment.Forced.one c0 fun _ => ?_
        simp [Machine.step, TM2.step, embPCM, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack]
        funext k; rcases k with k | k | k <;> [simp [mkPCStack, Function.update]; simp [mkPCStack, Function.update]; (cases k <;> simp [mkPCStack, Function.update])]
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h1.join (ih (b :: clk))
  have hDecLoop : ∀ (l : M.base.Λ) (r : M.base.σ) (stk : ∀ k, List (M.base.Γ k)) (clk cb : List Bool),
      (∃ k rest, clk = List.replicate k false ++ true :: rest ∧
        Segment.Forced N (embPCM A M 0 clk cb ⟨some l, r, stk⟩)
          (embPCM A M 2 (cb.reverse ++ List.replicate k true ++ false :: rest) [] ⟨some l, r, stk⟩)
          (2 * k + cb.length + 3)) ∨
      (clk = List.replicate clk.length false ∧ ¬ Segment.Stops N (embPCM A M 0 clk cb ⟨some l, r, stk⟩)) := by
    intro l r stk clk; induction clk with
    | nil =>
      intro cb; right; refine ⟨rfl, fun ⟨d, n, rn, hl, ha⟩ => ?_⟩
      cases rn with
      | refl => simp [embPCM] at hl
      | step ch mv tail =>
        have hm : N.step ch (embPCM A M 0 [] cb ⟨some l, r, stk⟩) =
            some ⟨none, .inr (M.base.initialState, none), mkPCStack A M (fun _ => []) stk [] [] cb⟩ := by
          simp [Machine.step, TM2.step, embPCM, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack]
          funext k; rcases k with k | k | k <;> [simp [mkPCStack, Function.update]; simp [mkPCStack, Function.update]; (cases k <;> simp [mkPCStack, Function.update])]
        rw [hm] at mv; cases Option.some.inj mv
        cases tail with
        | refl => simp [N, pcMachine] at ha
        | step _ mv2 _ => simp [Machine.step, TM2.step] at mv2
    | cons b clk ih =>
      intro cb; cases b with
      | true =>
        left; refine ⟨0, clk, rfl, ?_⟩
        have h1 : Segment.Forced N (embPCM A M 0 (true :: clk) cb ⟨some l, r, stk⟩)
            (embPCM A M 1 clk (false :: cb) ⟨some l, r, stk⟩) 1 := by
          refine Segment.Forced.one c0 fun _ => ?_
          simp [Machine.step, TM2.step, embPCM, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack]
          funext k; rcases k with k | k | k <;> [simp [mkPCStack, Function.update]; simp [mkPCStack, Function.update]; (cases k <;> simp [mkPCStack, Function.update])]
        have hr := hRew l r stk (false :: cb) clk
        have h1j := h1.join hr
        simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h1j
        exact by simpa [List.append_assoc] using h1j.widen (show 1 + (cb.length + 1 + 1) ≤ 2 * 0 + cb.length + 3 by omega)
      | false =>
        have h1 : Segment.Forced N (embPCM A M 0 (false :: clk) cb ⟨some l, r, stk⟩)
            (embPCM A M 0 clk (true :: cb) ⟨some l, r, stk⟩) 1 := by
          refine Segment.Forced.one c0 fun _ => ?_
          simp [Machine.step, TM2.step, embPCM, N, pcMachine, pcInstr, TM2.stepAux, mkPCStack]
          funext k; rcases k with k | k | k <;> [simp [mkPCStack, Function.update]; simp [mkPCStack, Function.update]; (cases k <;> simp [mkPCStack, Function.update])]
        rcases ih (true :: cb) with ⟨k, rest, rfl, hf⟩ | ⟨hzeros, hno⟩
        · left; refine ⟨k + 1, rest, rfl, ?_⟩
          have h1j := h1.join hf
          simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h1j
          rw [List.replicate_succ, List.append_assoc, List.cons_append]
          exact h1j.widen (show 1 + (2 * k + (cb.length + 1) + 3) ≤ 2 * (k + 1) + cb.length + 3 by omega)
        · right; refine ⟨by rw [List.length_cons, List.replicate_succ, ← hzeros], fun hs => hno (h1.sound hs)⟩
  have hDec : ∀ (l : M.base.Λ) (r : M.base.σ) (stk : ∀ k, List (M.base.Γ k)) (clk : List Bool),
      (0 < leVal clk → ∃ clk', clk'.length = clk.length ∧ leVal clk' + 1 = leVal clk ∧
        Segment.Forced N (embPCM A M 0 clk [] ⟨some l, r, stk⟩) (embPCM A M 2 clk' [] ⟨some l, r, stk⟩) (2 * clk.length + 2)) ∧
      (leVal clk = 0 → ¬ Segment.Stops N (embPCM A M 0 clk [] ⟨some l, r, stk⟩)) := by
    intro l r stk clk
    have hlvz : ∀ k, leVal (List.replicate k false) = 0 := fun k => by
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, leVal, ih]
    rcases hDecLoop l r stk clk [] with ⟨k, rest, rfl, hf⟩ | ⟨hzeros, hno⟩
    · refine ⟨fun _ => ⟨List.replicate k true ++ false :: rest, by simp, (leVal_dec_spec k rest).symm,
        by simpa using hf.widen (by simp)⟩, fun h0 => by have := leVal_dec_spec k rest; omega⟩
    · exact ⟨fun hp => by rw [hzeros, hlvz] at hp; omega, fun _ => hno⟩
  refine ⟨N, fun x y e tA ⟨runA⟩ => ?_⟩
  have hA : Segment.Forced N (N.start x) (embPCA A M (haltList A.tm ((unary e ++ y).map A.output.symm))) tA := by
    have hs : N.start x = embPCA A M (initList A.tm (x.map A.input.symm)) := by
      unfold Machine.start initList embPCA; congr 1; funext k; rcases k with k | k | k
      · by_cases h : k = A.tm.k₀
        · subst h; simp [N, pcMachine, mkPCStack]; rfl
        · simp [N, pcMachine, mkPCStack, h]
      · rfl
      · cases k <;> rfl
    rw [hs]
    refine Segment.Forced.map (M := N) c0 (embPCA A M) (fun u v huv _ => ?_) ⟨runA⟩
    rcases u with ⟨l, reg, stk⟩; cases l with
    | none => cases huv
    | some l =>
      cases Option.some.inj huv
      simp only [Machine.step, TM2.step, embPCA, Option.elim_some, N, pcMachine, pcInstr]
      convert congrArg some (@liftStmtA_aux A M N.base.decidableEqK A.tm.decidableEqK (A.tm.m l) reg stk) <;>
        rfl
  have hMid : embPCA A M (haltList A.tm ((unary e ++ y).map A.output.symm)) = st 0 (unary e ++ y) [] [] [true] := by
    unfold embPCA haltList st; congr 1; funext k; rcases k with k | k | k
    · by_cases h : k = A.tm.k₁
      · subst h; simp [mkPCStack, aOut]
      · simp [mkPCStack, aOut, h]
    · by_cases h : k = M.base.k₀
      · subst h; simp [mkPCStack, mIn]
      · simp [mkPCStack, mIn, h]
    · cases k <;> rfl
  let clk0 := List.replicate e false ++ [true]
  have hPre : Segment.Forced N (N.start x) (embPCM A M 0 clk0 [] (M.start y)) (tA + e + 2 * y.length + 5) := by
    have h1 := hInit e y [true]
    have h2 := hRev y [] clk0; rw [List.append_nil] at h2
    have h3 := hCopy y.reverse [] clk0; rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
    exact (((hA.join (hMid ▸ h1)).join h2).join h3).widen (by omega)
  have hStepM : ∀ ch l r stk clk, N.step ch (embPCM A M 2 clk [] ⟨some l, r, stk⟩) =
      some (embPCM A M 0 clk [] (@TM2.stepAux M.base.K M.base.Γ M.base.Λ M.base.σ M.base.decidableEqK (M.instructions ch l) r stk)) :=
    fun ch l r stk clk => by
      simp only [Machine.step, TM2.step, embPCM, Option.map_some, N, pcMachine, pcInstr]
      convert congrArg some (@liftStmtM_aux A M N.base.decidableEqK M.base.decidableEqK (M.instructions ch l) r stk clk) <;>
        rfl
  constructor
  · rintro ⟨c, time, rM, htime, hl, ha⟩
    have hSim : ∀ {u v : M.Config} {k : Nat} (_ : Run M.step u k v) (clk : List Bool),
        k ≤ leVal clk → clk.length = e + 1 →
        ∃ clk', Segment.Reach N (embPCM A M 0 clk [] u) (embPCM A M 0 clk' [] v) ((2 * e + 5) * k) := by
      clear rM htime hl ha c time
      intro u v k r; induction r with
      | refl => intro clk _ _; exact ⟨clk, 0, Nat.zero_le _, .refl _⟩
      | @step a b c' k' ch mv _ ih =>
        intro clk hkle hlen
        rcases a with ⟨l, reg, stk⟩; cases l with
        | none => cases mv
        | some l =>
          have hmv : M.step ch ⟨some l, reg, stk⟩ = some (@TM2.stepAux M.base.K M.base.Γ M.base.Λ M.base.σ M.base.decidableEqK (M.instructions ch l) reg stk) := rfl
          rw [hmv] at mv; cases Option.some.inj mv
          obtain ⟨clk', hlen', hval', hfd⟩ := (hDec l reg stk clk).1 (by omega)
          have hst := Segment.Reach.one (M := N) ch (hStepM ch l reg stk clk')
          obtain ⟨clk'', hr''⟩ := ih clk' (by omega) (hlen'.trans hlen)
          obtain ⟨p, hp, rp⟩ := (hfd.reach.then_run hst).then_run hr''
          exact ⟨clk'', p, hp.trans (by rw [hlen]; nlinarith), rp⟩
    obtain ⟨clk', hr⟩ := hSim rM clk0 (by rw [leVal_pow]; exact htime) (by simp [clk0])
    obtain ⟨tot, htot, rt⟩ := hPre.reach.then_run hr
    exact ⟨_, tot, rt, htot.trans (by nlinarith [htime]), by simp only [embPCM, hl]; rfl, by simp [N, pcMachine, embPCM, ha]⟩
  · rintro tN ⟨d, t, rN, _, hl, ha⟩
    have hstop := hPre.sound ⟨d, t, rN, hl, ha⟩
    have hBack : ∀ (fuel : Nat) (clk : List Bool) (u : M.Config),
        leVal clk ≤ fuel → Segment.Stops N (embPCM A M 0 clk [] u) →
        ∃ c time, Run M.step u time c ∧ time ≤ leVal clk ∧ c.l = none ∧ M.accept c.var = true := by
      intro fuel; induction fuel with
      | zero =>
        intro clk ⟨l, reg, stk⟩ h0 hs
        cases l with
        | none =>
          obtain ⟨d', n', rn', _, ha'⟩ := hs
          cases rn' with
          | refl => exact ⟨⟨none, reg, stk⟩, 0, .refl _, Nat.zero_le _, rfl, ha'⟩
          | step _ mv _ => simp [Machine.step, TM2.step, embPCM] at mv
        | some l => exact ((hDec l reg stk clk).2 (by omega) hs).elim
      | succ fuel ih =>
        intro clk ⟨l, reg, stk⟩ hle hs
        cases l with
        | none =>
          obtain ⟨d', n', rn', _, ha'⟩ := hs
          cases rn' with
          | refl => exact ⟨⟨none, reg, stk⟩, 0, .refl _, Nat.zero_le _, rfl, ha'⟩
          | step _ mv _ => simp [Machine.step, TM2.step, embPCM] at mv
        | some l =>
          by_cases h0 : leVal clk = 0
          · exact ((hDec l reg stk clk).2 h0 hs).elim
          · obtain ⟨clk', _, hval', hfd⟩ := (hDec l reg stk clk).1 (by omega)
            obtain ⟨ch, hs3⟩ := Segment.advance (M := N)
              (f := fun ch => embPCM A M 0 clk' [] (@TM2.stepAux M.base.K M.base.Γ M.base.Λ M.base.σ M.base.decidableEqK (M.instructions ch l) reg stk))
              (fun ch => hStepM ch l reg stk clk') (by simp only [embPCM]; intro h; cases h) (hfd.sound hs)
            obtain ⟨c, time, rM, htm, hlc, hac⟩ := ih clk' _ (by omega) hs3
            exact ⟨c, time + 1, .step ch (show M.step ch ⟨some l, reg, stk⟩ = _ from rfl) rM, by omega, hlc, hac⟩
    obtain ⟨c, time, rM, htm, hlc, hac⟩ := hBack (2 ^ e) clk0 (M.start y) (leVal_pow e).le hstop
    exact ⟨c, time, rM, htm.trans (leVal_pow e).le, hlc, hac⟩

end

/-! ### 2. Nondeterministic witness-guessing wrapper for `NEXP₂` -/

private inductive GuessS where | rev | cnt deriving DecidableEq
private instance : Fintype GuessS := Fintype.ofList [.rev, .cnt] (by intro s; cases s <;> simp)

private abbrev GVAlpha (B : Verifier) : B.tm.K ⊕ GuessS → Type
  | .inl k => B.tm.Γ k
  | .inr _ => Bool

private def liftStmtB (B : Verifier) :
    TM2.Stmt B.tm.Γ B.tm.Λ B.tm.σ →
    TM2.Stmt (GVAlpha B) (Fin 5 ⊕ B.tm.Λ) (B.tm.σ ⊕ Option Bool)
  | .push k f q => .push (.inl k) (fun | .inl r => f r | _ => f B.tm.initialState) (liftStmtB B q)
  | .peek k f q => .peek (.inl k) (fun | .inl r, b => .inl (f r b) | _, _ => .inl B.tm.initialState) (liftStmtB B q)
  | .pop k f q => .pop (.inl k) (fun | .inl r, b => .inl (f r b) | _, _ => .inl B.tm.initialState) (liftStmtB B q)
  | .load f q => .load (fun | .inl r => .inl (f r) | _ => .inl B.tm.initialState) (liftStmtB B q)
  | .branch f p q => .branch (fun | .inl r => f r | _ => false) (liftStmtB B p) (liftStmtB B q)
  | .goto f => .goto fun | .inl r => .inr (f r) | _ => .inr B.tm.main
  | .halt => .load (fun _ => .inr none) (.goto fun _ => .inl 4)

private def mkGVStack (B : Verifier) (sB : ∀ k, List (B.tm.Γ k)) (rev cnt : List Bool) :
    ∀ k : B.tm.K ⊕ GuessS, List (GVAlpha B k)
  | .inl k => sB k | .inr .rev => rev | .inr .cnt => cnt

private def embGVB (B : Verifier) (c : B.tm.Cfg) :
    TM2.Cfg (GVAlpha B) (Fin 5 ⊕ B.tm.Λ) (B.tm.σ ⊕ Option Bool) :=
  ⟨some (c.l.elim (.inl 4) .inr), match c.l with | none => .inr none | some _ => .inl c.var, mkGVStack B c.stk [] []⟩

private theorem mkGVStack_update {B : Verifier} [DecidableEq (B.tm.K ⊕ GuessS)] [DecidableEq B.tm.K]
    (sB : ∀ k, List (B.tm.Γ k)) (rev cnt : List Bool) (k : B.tm.K) (v : List (B.tm.Γ k)) :
    Function.update (mkGVStack B sB rev cnt) (.inl k) v = mkGVStack B (Function.update sB k v) rev cnt := by
  funext x; rcases x with x | x
  · by_cases h : x = k
    · subst h; simp [mkGVStack, Function.update]
    · simp [mkGVStack, Function.update, h]
  · cases x <;> simp [mkGVStack, Function.update]

private theorem mkGVStack_update_aux {B : Verifier} [DecidableEq (B.tm.K ⊕ GuessS)]
    (sB : ∀ k, List (B.tm.Γ k)) (rev cnt v : List Bool) :
    Function.update (mkGVStack B sB rev cnt) (.inr .rev) v = mkGVStack B sB v cnt ∧
    Function.update (mkGVStack B sB rev cnt) (.inr .cnt) v = mkGVStack B sB rev v := by
  constructor <;> (funext x; rcases x with x | x <;> [simp [mkGVStack, Function.update]; (cases x <;> simp [mkGVStack, Function.update])])

private theorem liftStmtB_aux (B : Verifier) [DecidableEq (B.tm.K ⊕ GuessS)] [DecidableEq B.tm.K]
    (q : TM2.Stmt B.tm.Γ B.tm.Λ B.tm.σ) (r : B.tm.σ) (stk : ∀ k, List (B.tm.Γ k)) :
    TM2.stepAux (liftStmtB B q) (.inl r) (mkGVStack B stk [] []) = embGVB B (TM2.stepAux q r stk) := by
  induction q generalizing r stk with
  | push k f q ih => simp only [liftStmtB, TM2.stepAux, mkGVStack, mkGVStack_update]; exact ih _ _
  | peek k f q ih => simp only [liftStmtB, TM2.stepAux, mkGVStack]; exact ih _ _
  | pop k f q ih => simp only [liftStmtB, TM2.stepAux, mkGVStack, mkGVStack_update]; exact ih _ _
  | load f q ih => simp only [liftStmtB, TM2.stepAux]; exact ih _ _
  | branch f p q ihp ihq => simp only [liftStmtB, TM2.stepAux]; cases f r <;> [exact ihq _ _; exact ihp _ _]
  | goto f => rfl
  | halt => rfl

private def gvInstr (B : Verifier) (ch : Option Bool) :
    Fin 5 ⊕ B.tm.Λ →
    TM2.Stmt (GVAlpha B) (Fin 5 ⊕ B.tm.Λ) (B.tm.σ ⊕ Option Bool)
  | .inl ⟨0, _⟩ =>
    .pop (.inl B.tm.k₀) (fun _ b => .inr (b.map B.input))
      (.branch (fun | .inr (some _) => true | _ => false)
        (.push (.inr .rev) (fun | .inr (some b) => b | _ => false)
          (.push (.inr .cnt) (fun _ => true) (.load (fun _ => .inr none) (.goto fun _ => .inl 0))))
        (.load (fun _ => .inr none) (.goto fun _ => .inl 1)))
  | .inl ⟨1, _⟩ =>
    match ch with
    | some b => .push (.inl B.tm.k₀) (fun _ => B.input.symm b) (.load (fun _ => .inr none) (.goto fun _ => .inl 1))
    | none => .load (fun _ => .inr none) (.goto fun _ => .inl 2)
  | .inl ⟨2, _⟩ =>
    .pop (.inr .rev) (fun _ b => .inr b)
      (.branch (fun | .inr (some _) => true | _ => false)
        (.push (.inl B.tm.k₀) (fun | .inr (some b) => B.input.symm b | _ => B.input.symm false)
          (.load (fun _ => .inr none) (.goto fun _ => .inl 2)))
        (.push (.inl B.tm.k₀) (fun _ => B.input.symm false)
          (.load (fun _ => .inr none) (.goto fun _ => .inl 3))))
  | .inl ⟨3, _⟩ =>
    .pop (.inr .cnt) (fun _ b => .inr b)
      (.branch (fun | .inr (some _) => true | _ => false)
        (.push (.inl B.tm.k₀) (fun _ => B.input.symm true)
          (.load (fun _ => .inr none) (.goto fun _ => .inl 3)))
        (.load (fun _ => .inl B.tm.initialState) (.goto fun _ => .inr B.tm.main)))
  | .inl ⟨_ + 4, _⟩ => .peek (.inl B.tm.k₁) (fun _ b => .inr (b.map B.output)) .halt
  | .inr l => liftStmtB B (B.tm.m l)

noncomputable section

private def gvMachine (B : Verifier) : Machine :=
  letI := B.tm.kFin; letI := B.tm.ΛFin; letI := B.tm.σFin; letI := B.tm.kDecidableEq
  { base := {
      K := B.tm.K ⊕ GuessS, Γ := GVAlpha B
      Λ := Fin 5 ⊕ B.tm.Λ, σ := B.tm.σ ⊕ Option Bool
      k₀ := .inl B.tm.k₀, k₁ := .inl B.tm.k₁, main := .inl 0, initialState := .inr none
      Γk₀Fin := B.tm.Γk₀Fin, m := gvInstr B none }
    workAlphabets := fun
      | .inl k => letI := B.symbolEq k; Fintype.ofList (B.symbolEnum k).entries (B.symbolEnum k).complete
      | .inr _ => inferInstance
    inputAlphabet := B.input, Choice := Option Bool, choiceFinite := inferInstance
    instructions := gvInstr B
    accept := fun | .inr (some true) => true | _ => false }

theorem nexp_of_poly_verifier (V : Generator) (p : Polynomial Nat)
    {L : List Bool → Prop}
    (complete : ∀ x : List Bool, L x →
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ V.generate (frame x w) = [true])
    (sound : ∀ x w : List Bool, (V.generate (frame x w)).head? = some true → L x) :
    NEXP₂ L := by
  let B : Verifier := Branch.restricted V
  let M := gvMachine B
  have := B.tm.kDecidableEq
  let bIn (xs : List Bool) (k : B.tm.K) : List (B.tm.Γ k) := if h : k = B.tm.k₀ then h ▸ xs.map B.input.symm else []
  let st (ph : Fin 5) (inp rev cnt : List Bool) : M.Config := ⟨some (.inl ph), .inr none, mkGVStack B (bIn inp) rev cnt⟩
  have hbIn_tail : ∀ xs, Function.update (bIn xs) B.tm.k₀ ((bIn xs B.tm.k₀).tail) = bIn xs.tail := fun xs => by
    funext k; by_cases h : k = B.tm.k₀
    · subst h; cases xs <;> simp [bIn]
    · simp [bIn, h]
  have hbIn_cons : ∀ xs b, Function.update (bIn xs) B.tm.k₀ (B.input.symm b :: bIn xs B.tm.k₀) = bIn (b :: xs) := fun xs b => by
    funext k; by_cases h : k = B.tm.k₀
    · subst h; simp [bIn]
    · simp [bIn, h]
  have hScan : ∀ (x rev cnt : List Bool), Segment.Forced M (st 0 x rev cnt)
      (st 1 [] (x.reverse ++ rev) (List.replicate x.length true ++ cnt)) (x.length + 1) := by
    intro x; induction x with
    | nil =>
      intro rev cnt; refine Segment.Forced.one none fun _ => ?_
      simp [Machine.step, TM2.step, st, M, gvMachine, gvInstr, TM2.stepAux, mkGVStack, bIn]
      funext k; rcases k with k | k
      · by_cases h : k = B.tm.k₀ <;> [ (subst h; simp [mkGVStack, Function.update]); simp [mkGVStack, Function.update, h] ]
      · cases k <;> simp [mkGVStack, Function.update]
    | cons b x ih =>
      intro rev cnt
      have h1 : Segment.Forced M (st 0 (b :: x) rev cnt) (st 0 x (b :: rev) (true :: cnt)) 1 := by
        refine Segment.Forced.one none fun _ => ?_
        simp [Machine.step, TM2.step, st, M, gvMachine, gvInstr, TM2.stepAux, mkGVStack, bIn]
        funext k; rcases k with k | k
        · by_cases h : k = B.tm.k₀ <;> [ (subst h; simp [mkGVStack, Function.update]); simp [mkGVStack, Function.update, h] ]
        · cases k <;> simp [mkGVStack, Function.update]
      have hj := h1.join (ih (b :: rev) (true :: cnt))
      simpa [List.reverse_cons, List.replicate_succ', List.append_assoc, Nat.add_comm 1] using hj
  have hGStep : ∀ (b : Bool) (inp rev cnt : List Bool), M.step (some b) (st 1 inp rev cnt) = some (st 1 (b :: inp) rev cnt) := by
    intro b inp rev cnt
    simp [Machine.step, TM2.step, st, M, gvMachine, gvInstr, TM2.stepAux, mkGVStack]
    funext k; rcases k with k | k
    · by_cases h : k = B.tm.k₀ <;> [ (subst h; simp [mkGVStack, Function.update, bIn]); simp [mkGVStack, Function.update, bIn, h] ]
    · cases k <;> simp [mkGVStack, Function.update]
  have hGuess : ∀ (w acc rev cnt : List Bool), Segment.Reach M (st 1 acc rev cnt) (st 1 (w.reverse ++ acc) rev cnt) w.length := by
    intro w; induction w with
    | nil => intro acc rev cnt; exact ⟨0, le_rfl, .refl _⟩
    | cons b w ih =>
      intro acc rev cnt
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using
        (Segment.Reach.one (M := M) (some b) (hGStep b acc rev cnt)).then_run (ih (b :: acc) rev cnt)
  have hRest : ∀ (rev acc cnt : List Bool), Segment.Forced M (st 2 acc rev cnt) (st 3 (false :: rev.reverse ++ acc) [] cnt) (rev.length + 1) := by
    intro rev; induction rev with
    | nil =>
      intro acc cnt; refine Segment.Forced.one none fun _ => ?_
      simp [Machine.step, TM2.step, st, M, gvMachine, gvInstr, TM2.stepAux, mkGVStack]
      funext k; rcases k with k | k
      · by_cases h : k = B.tm.k₀ <;> [ (subst h; simp [mkGVStack, Function.update, bIn]); simp [mkGVStack, Function.update, bIn, h] ]
      · cases k <;> simp [mkGVStack, Function.update]
    | cons b rev ih =>
      intro acc cnt
      have h1 : Segment.Forced M (st 2 acc (b :: rev) cnt) (st 2 (b :: acc) rev cnt) 1 := by
        refine Segment.Forced.one none fun _ => ?_
        simp [Machine.step, TM2.step, st, M, gvMachine, gvInstr, TM2.stepAux, mkGVStack]
        funext k; rcases k with k | k
        · by_cases h : k = B.tm.k₀ <;> [ (subst h; simp [mkGVStack, Function.update, bIn]); simp [mkGVStack, Function.update, bIn, h] ]
        · cases k <;> simp [mkGVStack, Function.update]
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h1.join (ih (b :: acc) cnt)
  have hCnt : ∀ (k : Nat) (acc : List Bool), Segment.Forced M (st 3 acc [] (List.replicate k true))
      (embGVB B (initList B.tm ((List.replicate k true ++ acc).map B.input.symm))) (k + 1) := by
    intro k; induction k with
    | zero =>
      intro acc; refine Segment.Forced.one none fun _ => ?_
      simp [Machine.step, TM2.step, st, embGVB, initList, M, gvMachine, gvInstr, TM2.stepAux, mkGVStack]
      funext j; rcases j with j | j
      · by_cases h : j = B.tm.k₀ <;> [ (subst h; simp [mkGVStack, Function.update, bIn]); simp [mkGVStack, Function.update, bIn, h] ]
      · cases j <;> simp [mkGVStack, Function.update]
    | succ k ih =>
      intro acc
      have h1 : Segment.Forced M (st 3 acc [] (List.replicate (k + 1) true))
          (st 3 (true :: acc) [] (List.replicate k true)) 1 := by
        refine Segment.Forced.one none fun _ => ?_
        simp [Machine.step, TM2.step, st, M, gvMachine, gvInstr, TM2.stepAux, mkGVStack, List.replicate_succ]
        funext j; rcases j with j | j
        · by_cases h : j = B.tm.k₀ <;> [ (subst h; simp [mkGVStack, Function.update, bIn]); simp [mkGVStack, Function.update, bIn, h] ]
        · cases j <;> simp [mkGVStack, Function.update]
      simpa [List.replicate_succ', List.append_assoc, Nat.add_comm 1] using h1.join (ih (true :: acc))
  have hRunB : ∀ u : List Bool,
      ∃ d, Segment.Forced M (embGVB B (initList B.tm (u.map B.input.symm))) d (V.clock.eval u.length + 1) ∧
        d.l = none ∧ M.accept d.var = ((V.generate u).head? == some true) := by
    intro u
    let F := RawSATBatch.timedGenerator V
    obtain ⟨c, rB, heq⟩ := FiniteControl.realize F.tm F.inputAlphabet F.outputAlphabet u
      (haltList F.tm ((V.generate u).map F.outputAlphabet.symm)) (F.outputsFun u)
    have hhalt : c.l = none := congrArg (fun z : F.tm.Cfg => z.l) heq
    have hout : c.stk B.tm.k₁ = (V.generate u).map B.output.symm := by
      have out := congrArg (fun z : F.tm.Cfg => z.stk F.tm.k₁) heq
      change (FiniteControl.erase c).stk F.tm.k₁ = (haltList F.tm _).stk F.tm.k₁ at out
      rw [BitMachineCompose.halt_at] at out
      apply List.map_injective_iff.mpr (@Subtype.val_injective _ (fun z =>
        Sigma.mk F.tm.k₁ z ∈ FiniteControl.pool F.tm F.inputAlphabet F.outputAlphabet))
      erw [List.map_map]; exact out
    have hf1 : Segment.Forced M (embGVB B (initList B.tm (u.map B.input.symm))) (embGVB B c) (V.clock.eval u.length) := by
      refine Segment.Forced.map (M := M) (X := B.tm.Cfg) none (embGVB B) (fun a b hab _ => ?_) (by exact rB)
      rcases a with ⟨l, reg, stk⟩; cases l with
      | none => cases hab
      | some l =>
        cases Option.some.inj hab
        simp only [Machine.step, TM2.step, embGVB, Option.elim_some, M, gvMachine, gvInstr]
        convert congrArg some (@liftStmtB_aux B M.base.decidableEqK B.tm.decidableEqK (B.tm.m l) reg stk) <;>
          rfl
    let d : M.Config := ⟨none, .inr (V.generate u).head?, mkGVStack B c.stk [] []⟩
    have hf2 : Segment.Forced M (embGVB B c) d 1 := by
      rcases c with ⟨cl, cv, cs⟩
      dsimp only at hhalt hout d
      subst hhalt
      refine Segment.Forced.one none fun ch => ?_
      change some (@TM2.stepAux _ _ _ _ M.base.decidableEqK (gvInstr B ch (.inl ⟨4, by decide⟩)) (.inr none) (mkGVStack B cs [] [])) = some d
      simp [gvInstr, TM2.stepAux, mkGVStack, hout, d]; rfl
    refine ⟨d, hf1.join hf2, rfl, ?_⟩
    simp only [M, gvMachine, d]
    cases (V.generate u).head? with
    | none => rfl
    | some b => cases b <;> rfl
  obtain ⟨cDeg, hcd⟩ : ∃ c : Nat, ∀ m, V.clock.eval m ≤ (m + 2) ^ c := by
    induction V.clock using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨ca, hca⟩ := ha; obtain ⟨cb, hcb⟩ := hb
      refine ⟨max ca cb + 1, fun m => ?_⟩
      rw [eval_add, pow_succ]
      have ea := (hca m).trans (Nat.pow_le_pow_right (by omega) (le_max_left ca cb))
      have eb := (hcb m).trans (Nat.pow_le_pow_right (by omega) (le_max_right ca cb))
      nlinarith
    | monomial k c =>
      refine ⟨k + c + 1, fun m => ?_⟩
      rw [eval_monomial]
      have := Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (show 2 ≤ m + 2 by omega) c))
        (Nat.pow_le_pow_left (show m ≤ m + 2 by omega) k)
      rw [← pow_add] at this
      exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
  let Q : Polynomial Nat := C (cDeg + 2) * (X + p + C 4)
  refine ⟨Q, M, fun x => ?_⟩
  have hStart : M.start x = st 0 x [] [] := by
    unfold Machine.start initList st; congr 1; funext k; rcases k with k | k
    · by_cases h : k = B.tm.k₀
      · subst h; simp [M, gvMachine, mkGVStack, bIn]; rfl
      · simp [M, gvMachine, mkGVStack, bIn, h]
    · cases k <;> rfl
  have hS := hScan x [] []; rw [List.append_nil, List.append_nil] at hS
  have hPost : ∀ w : List Bool,
      Segment.Forced M (st 2 w x.reverse (List.replicate x.length true))
        (embGVB B (initList B.tm ((frame x w).map B.input.symm))) (2 * x.length + 2) := by
    intro w
    have hr := hRest x.reverse w (List.replicate x.length true)
    rw [List.reverse_reverse, List.length_reverse] at hr
    have hc := hCnt x.length (false :: x ++ w)
    have hf : List.replicate x.length true ++ (false :: x ++ w) = frame x w := by
      simp [frame, unary, List.append_assoc]
    rw [hf] at hc
    exact (hr.join hc).widen (by omega)
  constructor
  · intro hx
    obtain ⟨w, hw, hV⟩ := complete x hx
    have hg := hGuess w.reverse [] x.reverse (List.replicate x.length true)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hg
    have hstop : Segment.Reach M (st 1 w x.reverse (List.replicate x.length true))
        (st 2 w x.reverse (List.replicate x.length true)) 1 := Segment.Reach.one none rfl
    obtain ⟨d, hfb, hld, had⟩ := hRunB (frame x w)
    rw [hV] at had
    obtain ⟨tot, htot, rt⟩ := (((hS.reach.then_run hg).then_run hstop).then_run (hPost w).reach).then_run hfb.reach
    rw [← hStart] at rt
    refine ⟨d, tot, rt, htot.trans ?_, hld, had⟩
    set n := x.length; set E := n + p.eval n + 4
    have hu : (frame x w).length + n + 5 ≤ 2 ^ E := by
      simp only [frame, List.length_append, unary_length]
      have h1 : 2 ^ p.eval n ≤ 2 ^ (n + p.eval n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 3 * n + 6 ≤ 3 * 2 ^ (n + 2) := by
        have : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
        omega
      have h3 : 2 ^ (n + 2) ≤ 2 ^ (n + p.eval n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : 2 ^ E = 4 * 2 ^ (n + p.eval n + 2) := by
        show 2 ^ (n + p.eval n + 4) = _; rw [show n + p.eval n + 4 = (n + p.eval n + 2) + 2 by omega, pow_add]; ring
      omega
    have hvc : V.clock.eval (frame x w).length ≤ 2 ^ (cDeg * E) :=
      (hcd _).trans ((Nat.pow_le_pow_left (show (frame x w).length + 2 ≤ 2 ^ E by omega) cDeg).trans (by rw [← pow_mul, Nat.mul_comm]))
    have hq : Q.eval n = (cDeg + 2) * E := by simp [Q, E, eval_mul, eval_add, eval_X]
    dsimp only; rw [hq]
    have hpow1 : 2 ^ (cDeg * E) ≤ 2 ^ ((cDeg + 1) * E) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hpow2 : 2 ^ E ≤ 2 ^ ((cDeg + 1) * E) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hpow3 : 2 * 2 ^ ((cDeg + 1) * E) ≤ 2 ^ ((cDeg + 2) * E) := by
      rw [show (cDeg + 2) * E = (cDeg + 1) * E + E by ring, pow_add]
      have : 2 ^ 1 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    simp only [frame, List.length_append, unary_length] at hu
    change n + 1 + w.length + 1 + (2 * n + 2) + (V.clock.eval (frame x w).length + 1) ≤ 2 ^ ((cDeg + 2) * E)
    omega
  · rintro ⟨d, t, rt, _, hld, had⟩
    rw [hStart] at rt
    have hs1 := hS.sound ⟨d, t, rt, hld, had⟩
    have hExtract : ∀ acc, Segment.Stops M (st 1 acc x.reverse (List.replicate x.length true)) →
        ∃ w, Segment.Stops M (st 2 w x.reverse (List.replicate x.length true)) := by
      intro acc ⟨d', t', rt', hld', had'⟩
      generalize he : st 1 acc x.reverse (List.replicate x.length true) = s at rt'
      induction rt' generalizing acc with
      | refl => simp [← he, st] at hld'
      | step ch mv tail ih =>
        rw [← he] at mv
        cases ch with
        | none => cases Option.some.inj mv; exact ⟨acc, _, _, tail, hld', had'⟩
        | some b => rw [hGStep] at mv; cases Option.some.inj mv; exact ih (b :: acc) hld' had' rfl
    obtain ⟨w, hs2⟩ := hExtract [] hs1
    obtain ⟨d', hfb, hld', had'⟩ := hRunB (frame x w)
    have heq := Segment.final (M := M) hld' (hfb.sound ((hPost w).sound hs2))
    rw [heq] at had'
    exact sound x w (by simpa using had'.symm)

end

end NPOracle.GameComplexity
