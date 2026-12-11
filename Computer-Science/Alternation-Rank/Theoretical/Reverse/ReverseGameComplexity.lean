import Theoretical.Reverse.ReverseGameComplexityModel
import Theoretical.Reverse.ReverseGameR3Metric
import Theoretical.Machines.BitOracle.BitOraclePrecompose
import Theoretical.Machines.BitOracle.BitOracleAppendInput
import Theoretical.Machines.BitOracle.BitOracleRecode
import Theoretical.Rank.RankBranchCompile
import Theoretical.Machines.Core.EncodedRankVerifier
import Theoretical.Rank.RankComplexity
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.ReverseGame

open Turing StateTransition Polynomial ThresholdEncoding ActualRankEncoding
  SATQueryCertificate BitEmit

/-! ### Closure of `FP^{NEXP₂}` under `Krentel.MetricReduction` and `PolyReduces` -/

theorem polyReduces_of_computes {P Q : List Bool → Prop} {f : List Bool → List Bool}
    (hf : Computes f) (hiff : ∀ w, P w ↔ Q (f w)) : NondeterministicTime.PolyReduces P Q :=
  ⟨f, tm2_of_computes hf, hiff⟩

theorem oracle_step_bound (M : BitOracleTime.Machine) :
    ∃ B : Nat, ∀ (O : List Bool → Bool) (a b : M.base.Cfg) (k : M.base.K),
      M.step O a = some b → (b.stk k).length ≤ (a.stk k).length + B := by
  let _ := M.base.kDecidableEq
  let _ := M.base.ΛFin
  let B := Finset.univ.sup fun l : M.base.Λ =>
    max (StackRunSize.pushBound (M.base.m l))
      (max (StackRunSize.pushBound (M.resume l false)) (StackRunSize.pushBound (M.resume l true)))
  refine ⟨B, fun O a b k hstep => ?_⟩
  rcases a with ⟨l, r, t⟩
  cases l with
  | none => cases hstep
  | some l =>
    have hl := Finset.le_sup (f := fun l : M.base.Λ =>
      max (StackRunSize.pushBound (M.base.m l))
        (max (StackRunSize.pushBound (M.resume l false)) (StackRunSize.pushBound (M.resume l true))))
      (Finset.mem_univ l)
    unfold BitOracleTime.Machine.step at hstep
    dsimp only at hstep
    cases hc : M.calls l with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep
      have hb := Option.some.inj hstep
      subst hb
      exact (StackRunSize.aux_length _ _ _ _).trans (Nat.add_le_add_left (le_trans (le_max_left _ _) hl) _)
    | true =>
      simp only [hc, ite_true] at hstep
      have hb := Option.some.inj hstep
      subst hb
      cases O ((t M.queryStack).map M.queryAlphabet)
      · exact (StackRunSize.aux_length _ _ _ _).trans
          (Nat.add_le_add_left (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hl)) _)
      · exact (StackRunSize.aux_length _ _ _ _).trans
          (Nat.add_le_add_left (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hl)) _)

theorem oracle_output_length (M : BitOracleTime.Machine) (L : List Bool → Prop)
    (time : Polynomial Nat) (f : List Bool → List Bool)
    (h : BitOracleTime.ComputesIn M L time f) (hne : M.base.k₁ ≠ M.base.k₀) :
    ∃ bound : Polynomial Nat, ∀ w, (f w).length ≤ bound.eval w.length := by
  let _ := M.base.kDecidableEq
  obtain ⟨B, hB⟩ := oracle_step_bound M
  have hiter : ∀ (n : Nat) (a b : M.base.Cfg),
      (flip bind (M.step (BitOracleTime.characteristic L)))^[n] (some a) = some b →
      (b.stk M.base.k₁).length ≤ (a.stk M.base.k₁).length + n * B := by
    intro n; induction n with
    | zero => intro a b hr; obtain rfl := Option.some.inj hr; simp
    | succ n ih =>
      intro a b hr
      rw [Function.iterate_succ_apply] at hr
      cases hs : M.step (BitOracleTime.characteristic L) a with
      | none =>
        have : (flip bind (M.step (BitOracleTime.characteristic L)))^[n] none = none :=
          Function.iterate_fixed rfl n
        have h1 : flip Option.bind (M.step (BitOracleTime.characteristic L)) (some a) = none := by
          simp [flip, hs]
        change (flip Option.bind (M.step (BitOracleTime.characteristic L)))^[n]
          (flip Option.bind (M.step (BitOracleTime.characteristic L)) (some a)) = some b at hr
        rw [h1] at hr
        change (flip bind (M.step (BitOracleTime.characteristic L)))^[n] none = some b at hr
        rw [this] at hr; cases hr
      | some a' =>
        have h1 : flip bind (M.step (BitOracleTime.characteristic L)) (some a) = some a' := by
          simp [flip, hs]
        rw [h1] at hr
        have h1' := hB _ _ _ M.base.k₁ hs
        have h2 := ih _ _ hr
        rw [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨C B * time, fun w => ?_⟩
  obtain ⟨c, ⟨⟨⟨steps, hrun⟩, hle⟩⟩, _, hout⟩ := h w
  rw [← hout, List.length_map]
  have hinit : ((initList M.base (w.map M.inputAlphabet.symm)).stk M.base.k₁).length = 0 := by
    simp [initList, hne]
  have h1 := hiter steps _ c hrun
  rw [hinit, Nat.zero_add] at h1
  simp only [eval_mul, eval_C]
  exact h1.trans (by rw [Nat.mul_comm steps B]; exact Nat.mul_le_mul_left B hle)

private noncomputable def recodeOut (M : BitOracleTime.Machine) (hne : M.base.k₁ ≠ M.base.k₀) :
    BitOracleTime.Machine :=
  letI := M.base.kDecidableEq
  letI := M.base.kFin
  letI := M.base.ΛFin
  letI := M.base.σFin
  letI := M.base.Γk₀Fin
  let Δ : M.base.K → Type := fun k => if k = M.base.k₁ then Bool else M.base.Γ k
  let e : ∀ k, M.base.Γ k ≃ Δ k := fun k =>
    if h : k = M.base.k₁ then
      (h ▸ M.outputAlphabet).trans (Equiv.cast (by simp [Δ, h]))
    else Equiv.cast (by simp [Δ, h])
  { base :=
      { K := M.base.K
        Γ := Δ
        Λ := M.base.Λ
        σ := M.base.σ
        k₀ := M.base.k₀
        k₁ := M.base.k₁
        main := M.base.main
        initialState := M.base.initialState
        Γk₀Fin := by dsimp [Δ]; rw [ite_eq_right hne.symm]; exact M.base.Γk₀Fin
        m := fun l => BitOracleSequence.recode e (M.base.m l) }
    inputAlphabet := (Equiv.cast (by dsimp [Δ]; rw [ite_eq_right hne.symm])).trans M.inputAlphabet
    outputAlphabet := Equiv.cast (by dsimp [Δ]; rw [ite_eq_left rfl])
    queryStack := M.queryStack
    queryAlphabet := (e M.queryStack).symm.trans M.queryAlphabet
    calls := M.calls
    resume := fun l b => BitOracleSequence.recode e (M.resume l b) }

private theorem recodeOut_computesIn (M : BitOracleTime.Machine) (hne : M.base.k₁ ≠ M.base.k₀)
    {L : List Bool → Prop} {time : Polynomial Nat} {f : List Bool → List Bool}
    (h : BitOracleTime.ComputesIn M L time f) :
    BitOracleTime.ComputesIn (recodeOut M hne) L time f := by
  let := M.base.kDecidableEq
  let Δ : M.base.K → Type := fun k => if k = M.base.k₁ then Bool else M.base.Γ k
  let e : ∀ k, M.base.Γ k ≃ Δ k := fun k =>
    if h : k = M.base.k₁ then
      (h ▸ M.outputAlphabet).trans (Equiv.cast (by simp [Δ, h]))
    else Equiv.cast (by simp [Δ, h])
  have hstep : ∀ (a b : M.base.Cfg),
      M.step (BitOracleTime.characteristic L) a = some b →
      (recodeOut M hne).step (BitOracleTime.characteristic L) (BitOracleSequence.recorded e a) =
        some (BitOracleSequence.recorded e b) := by
    rintro ⟨l, r, t⟩ b hs
    cases l with
    | none => cases hs
    | some l =>
      have hq : ((t M.queryStack).map (e M.queryStack)).map ((e M.queryStack).symm.trans M.queryAlphabet) =
          (t M.queryStack).map M.queryAlphabet := by simp [List.map_map, Function.comp_def]
      unfold BitOracleTime.Machine.step at hs ⊢
      dsimp only [recodeOut, BitOracleSequence.recorded] at hs ⊢
      by_cases hc : M.calls l = true
      · simp only [hc, ite_true] at hs ⊢
        have hb := Option.some.inj hs
        have hq' : (List.map (e M.queryStack) (t M.queryStack)).map (fun x => M.queryAlphabet ((e M.queryStack).symm x)) =
            (t M.queryStack).map M.queryAlphabet := by simp [List.map_map, Function.comp_def]
        change some (TM2.stepAux (BitOracleSequence.recode e (M.resume l
          (BitOracleTime.characteristic L (List.map (fun x => M.queryAlphabet ((e M.queryStack).symm x))
            (List.map (e M.queryStack) (t M.queryStack)))))) r _) = _
        rw [hq', BitOracleSequence.recode_aux, hb]; rfl
      · simp only [hc] at hs ⊢
        have hb := Option.some.inj hs
        change some (TM2.stepAux (BitOracleSequence.recode e (M.base.m l)) r _) = _
        rw [BitOracleSequence.recode_aux, hb]; rfl
  intro w
  obtain ⟨c, ⟨run⟩, hhalt, hout⟩ := h w
  have hmapped := map_timed_run (BitOracleSequence.recorded e) hstep ⟨run⟩
  have hstart : BitOracleSequence.recorded e (initList M.base (w.map M.inputAlphabet.symm)) =
      initList (recodeOut M hne).base (w.map (recodeOut M hne).inputAlphabet.symm) := by
    have aux : ∀ (k : M.base.K),
        ((initList M.base (w.map M.inputAlphabet.symm)).stk k).map (e k) =
        (initList (recodeOut M hne).base (w.map (recodeOut M hne).inputAlphabet.symm)).stk k := by
      intro k
      by_cases hk : k = M.base.k₀
      · subst hk
        rw [BitMachineCompose.init_at M.base]
        refine .trans ?_ (BitMachineCompose.init_at (recodeOut M hne).base _).symm
        have hm : ∀ {α β : Type} (p1 : α = β) (p2 : β = α) (f : Bool → α),
            List.map (Equiv.cast p1) (List.map f w) = List.map (fun b => (Equiv.cast p2).symm (f b)) w := by
          intro α β p1; subst p1; intro p2 f; simp [List.map_map]
        simp only [e, hne.symm, recodeOut, dite_false]
        exact hm (by dsimp [Δ]; rw [ite_eq_right hne.symm]) (by dsimp [Δ]; rw [ite_eq_right hne.symm]) M.inputAlphabet.symm
      · rw [BitMachineCompose.init_else M.base _ hk]
        exact (BitMachineCompose.init_else (recodeOut M hne).base _ hk).symm
    exact congrArg (TM2.Cfg.mk _ _) (funext aux)
  rw [hstart] at hmapped
  refine ⟨BitOracleSequence.recorded e c, hmapped, hhalt, ?_⟩
  change ((c.stk M.base.k₁).map (e M.base.k₁)).map (Equiv.cast _) = f w
  simp only [e, ↓reduceDIte, List.map_map, Function.comp_def, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq]
  exact hout

theorem fpnexp_of_metric_reduction {f g : List Bool → List Bool}
    (hfg : Krentel.MetricReduction f g) (hg : InFPNEXP₂ g) : InFPNEXP₂ f := by
  obtain ⟨pre, post, heq⟩ := hfg
  obtain ⟨L, hL, M, tM, hM⟩ := hg
  have hpre1 : Computes (fun u => pre.generate ((readFrame u).map Prod.fst |>.getD [])) :=
    Writes.computes ((Writes.input id).readFrame_parts.2.1.map ⟨pre, rfl⟩)
  obtain ⟨G1, hG1⟩ := hpre1
  let F1 := RawSATBatch.timedGenerator G1
  let M1 := BitOraclePrecompose.machine F1.tm F1.inputAlphabet F1.outputAlphabet M
  have hM1 := BitOraclePrecompose.polynomial_precompose F1 M L tM hM
  have hne : M1.base.k₁ ≠ M1.base.k₀ := by intro h; cases h
  let M2 := recodeOut M1 hne
  have hM2 := recodeOut_computesIn M1 hne hM1
  obtain ⟨rBnd, hrBnd⟩ := oracle_output_length M2 L _ _ hM2 hne
  have hIn2 : M2.base.Γ M2.base.k₀ = Bool := by
    change (if M1.base.k₀ = M1.base.k₁ then Bool else F1.tm.Γ F1.tm.k₀) = Bool
    rw [ite_eq_right hne.symm]; exact G1.inputBool
  have hOut2 : M2.base.Γ M2.base.k₁ = Bool := by
    change (if M1.base.k₁ = M1.base.k₁ then Bool else M1.base.Γ M1.base.k₁) = Bool
    rw [ite_eq_left rfl]
  have hInEq2 : M2.inputAlphabet = Equiv.cast hIn2 := by
    ext x
    have hc : ∀ {α β γ : Type} (h1 : α = β) (h2 : β = γ) (z : α),
        (Equiv.cast h2) ((Equiv.cast h1) z) = Equiv.cast (h1.trans h2) z := by
      rintro _ _ _ rfl rfl _; rfl
    have h1 : M2.base.Γ M2.base.k₀ = G1.machine.Γ G1.machine.k₀ := by
      change (if M1.base.k₀ = M1.base.k₁ then Bool else F1.tm.Γ F1.tm.k₀) = _
      rw [ite_eq_right hne.symm]; rfl
    exact hc h1 G1.inputBool x
  have hOutEq2 : M2.outputAlphabet = Equiv.cast hOut2 := rfl
  let Fp := RawSATBatch.timedGenerator post
  have hM3 := BitOracleAppendInput.polynomial_append_input M2 L _ rBnd hM2 hrBnd
    hIn2 hOut2 hInEq2 hOutEq2 Fp post.inputBool rfl
  have hfr : Computes (fun w => frame w []) :=
    Writes.computes ((Writes.input id).pair (Writes.fixed id []))
  obtain ⟨G0, hG0⟩ := hfr
  let F0 := RawSATBatch.timedGenerator G0
  have hM4 := BitOraclePrecompose.polynomial_precompose F0 _ L _ hM3
  have ⟨M4, t4, hM4'⟩ : ∃ (M4 : BitOracleTime.Machine) (t4 : Polynomial Nat),
      BitOracleTime.ComputesIn M4 L t4 (fun bits => post.generate (G0.generate bits ++ g (G1.generate (G0.generate bits)))) :=
    ⟨_, _, hM4⟩
  refine ⟨L, hL, M4, t4, fun w => ?_⟩
  obtain ⟨c, hrun, hhalt, hout⟩ := hM4' w
  refine ⟨c, hrun, hhalt, hout.trans ?_⟩
  rw [hG0, hG1]; dsimp only; rw [readFrame_encode, Option.map_some, Option.getD_some]
  have hfa : frame w [] ++ g (pre.generate w) = frame w (g (pre.generate w)) := by
    simp [frame, List.append_assoc]
  rw [hfa, ← heq w]

theorem fpnexp_of_computes {f : List Bool → List Bool} (hf : Computes f) : InFPNEXP₂ f := by
  let S := fun w : List Bool => frame w (BitOracleTime.globalRankBits w)
  have hpost : Writes S f := ((Writes.input S).readFrame_parts.2.1.eq fun w => by simp [S, readFrame_encode]).map hf
  exact fpnexp_of_metric_reduction (metricReduction_on BitEmit.self hpost fun _ => rfl)
    BitOracleTime.global_exact_polytime

/-! ### `nexp_of_poly_verifier`: arbitrary-length nondeterministic guessing before a `Generator` -/

private inductive ExpAux | inp | rev | len deriving DecidableEq
private instance : Fintype ExpAux :=
  Fintype.ofList [.inp, .rev, .len] (by rintro (_ | _ | _) <;> simp)

private inductive ExpCtrl | scan | guess | restore | sep | writeLen | report deriving DecidableEq
private instance : Fintype ExpCtrl :=
  Fintype.ofList [.scan, .guess, .restore, .sep, .writeLen, .report] (by rintro (_ | _ | _ | _ | _ | _) <;> simp)

private def expBack (B : TodaExistential.Timed.Verifier) :
    StackPhaseLink.Phase B.tm.Γ B.tm.Λ B.tm.σ
      (Sum.elim (fun _ : ExpAux => Bool) B.tm.Γ) (ExpCtrl ⊕ B.tm.Λ) (Option Bool ⊕ B.tm.σ) where
  slot := .inr
  alphabet _ := rfl
  load := Sum.elim (fun _ => B.tm.initialState) id
  save := .inr
  label := .inr
  stop := .inl .report

private def expCtrlCode (B : TodaExistential.Timed.Verifier) (ch : Option Bool) :
    ExpCtrl → TM2.Stmt (Sum.elim (fun _ : ExpAux => Bool) B.tm.Γ) (ExpCtrl ⊕ B.tm.Λ) (Option Bool ⊕ B.tm.σ)
  | .scan => .pop (.inl .inp) (fun _ b => .inl b)
      (.branch (fun r => (Sum.elim id (fun _ => none) r).isSome)
        (.push (.inl .rev) (fun r => (Sum.elim id (fun _ => none) r).getD false)
          (.push (.inl .len) (fun _ => true) (.load (fun _ => .inl none) (.goto fun _ => .inl .scan))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .guess)))
  | .guess => match ch with
      | some b => .push (.inr B.tm.k₀) (fun _ => B.input.symm b) (.load (fun _ => .inl none) (.goto fun _ => .inl .guess))
      | none => .load (fun _ => .inl none) (.goto fun _ => .inl .restore)
  | .restore => .pop (.inl .rev) (fun _ b => .inl b)
      (.branch (fun r => (Sum.elim id (fun _ => none) r).isSome)
        (.push (.inr B.tm.k₀) (fun r => B.input.symm ((Sum.elim id (fun _ => none) r).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .restore)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .sep)))
  | .sep => .push (.inr B.tm.k₀) (fun _ => B.input.symm false) (.load (fun _ => .inl none) (.goto fun _ => .inl .writeLen))
  | .writeLen => .pop (.inl .len) (fun _ b => .inl b)
      (.branch (fun r => (Sum.elim id (fun _ => none) r).isSome)
        (.push (.inr B.tm.k₀) (fun _ => B.input.symm true) (.load (fun _ => .inl none) (.goto fun _ => .inl .writeLen)))
        (.load (fun _ => .inr B.tm.initialState) (.goto fun _ => .inr B.tm.main)))
  | .report => .peek (.inr B.tm.k₁) (fun _ b => .inl (b.map B.output)) .halt

@[instance_reducible] private noncomputable def expWorkFin (B : TodaExistential.Timed.Verifier)
    (k : B.tm.K) : Fintype (B.tm.Γ k) :=
  letI := B.symbolEq k
  Fintype.ofList (B.symbolEnum k).entries (B.symbolEnum k).complete

private noncomputable def expBranchMachine (B : TodaExistential.Timed.Verifier) :
    NondeterministicTime.Machine :=
  letI := B.tm.kDecidableEq
  letI := B.tm.kFin
  letI := B.tm.ΛFin
  letI := B.tm.σFin
  let instr (ch : Option Bool) : ExpCtrl ⊕ B.tm.Λ →
      TM2.Stmt (Sum.elim (fun _ : ExpAux => Bool) B.tm.Γ) (ExpCtrl ⊕ B.tm.Λ) (Option Bool ⊕ B.tm.σ)
    | .inl c => expCtrlCode B ch c
    | .inr l => StackPhaseLink.code (expBack B) (B.tm.m l)
  { base :=
      { K := ExpAux ⊕ B.tm.K
        Γ := Sum.elim (fun _ => Bool) B.tm.Γ
        Λ := ExpCtrl ⊕ B.tm.Λ
        σ := Option Bool ⊕ B.tm.σ
        k₀ := .inl .inp
        k₁ := .inl .rev
        main := .inl .scan
        initialState := .inl none
        Γk₀Fin := inferInstanceAs (Fintype Bool)
        m := instr none }
    workAlphabets := fun | .inl _ => inferInstanceAs (Fintype Bool) | .inr k => expWorkFin B k
    inputAlphabet := Equiv.refl Bool
    Choice := Option Bool
    choiceFinite := inferInstance
    instructions := instr
    accept := fun | .inl (some true) => true | _ => false }

private def expTapes (B : TodaExistential.Timed.Verifier) (inp rev len : List Bool)
    (bt : ∀ k : B.tm.K, List (B.tm.Γ k)) : ∀ k : ExpAux ⊕ B.tm.K, List (Sum.elim (fun _ => Bool) B.tm.Γ k)
  | .inl .inp => inp
  | .inl .rev => rev
  | .inl .len => len
  | .inr k => bt k

private noncomputable def expStage (B : TodaExistential.Timed.Verifier) (c : ExpCtrl)
    (inp rev len arg : List Bool) : (expBranchMachine B).Config :=
  ⟨some (.inl c), .inl none, expTapes B inp rev len (initList B.tm (arg.map B.input.symm)).stk⟩

theorem poly_le_two_pow (p : Polynomial Nat) :
    ∃ C k : Nat, ∀ m : Nat, p.eval m ≤ C * (m + 1) ^ k := by
  refine ⟨p.eval 1 + 1, p.natDegree, fun m => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have h1 : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i * m ^ i ≤ p.coeff i * (m + 1) ^ p.natDegree := by
    intro i hi
    have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ m) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos m) hle))
  calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * m ^ i
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (m + 1) ^ p.natDegree := Finset.sum_le_sum h1
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (m + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
    _ = p.eval 1 * (m + 1) ^ p.natDegree := by rw [Polynomial.eval_eq_sum_range]; simp
    _ ≤ (p.eval 1 + 1) * (m + 1) ^ p.natDegree := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem nexp_of_poly_verifier {L : List Bool → Prop} (V : Generator) (wLen : Polynomial Nat)
    (hcomplete : ∀ x, L x → ∃ w, w.length ≤ 2 ^ wLen.eval x.length ∧ (V.generate (frame x w)).headD false = true)
    (hsound : ∀ x w, (V.generate (frame x w)).headD false = true → L x) :
    NondeterministicTime.NEXP₂ L := by
  open NondeterministicTime.Segment in
  let B := NondeterministicTime.Branch.restricted V
  let M := expBranchMachine B
  let := B.tm.kDecidableEq
  have hrep : ∀ (m : Nat) (l : List Bool), List.replicate m true ++ true :: l = true :: (List.replicate m true ++ l) := by
    intro m l; induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]
  have hupd_self : ∀ {α : Type} {β : α → Type} (d : DecidableEq α) (f : ∀ a, β a) (a : α) (v : β a),
      @Function.update α β d f a v a = v := fun d f a v => by
    unfold Function.update; simp
  have hupd_ne : ∀ {α : Type} {β : α → Type} (d : DecidableEq α) (f : ∀ a, β a) {a b : α} (v : β a),
      b ≠ a → @Function.update α β d f a v b = f b := by
    intro α β d f a b v h; unfold Function.update; simp [h]
  have hupdArg : ∀ (d : DecidableEq (ExpAux ⊕ B.tm.K)) (inp rev len arg : List Bool) (b : Bool),
      @Function.update (ExpAux ⊕ B.tm.K) (fun k => List (Sum.elim (fun _ => Bool) B.tm.Γ k)) d
        (expTapes B inp rev len (initList B.tm (arg.map B.input.symm)).stk)
        (.inr B.tm.k₀) (B.input.symm b :: (initList B.tm (arg.map B.input.symm)).stk B.tm.k₀) =
      expTapes B inp rev len (initList B.tm ((b :: arg).map B.input.symm)).stk := by
    intro d inp rev len arg b; funext k; rcases k with (_ | _ | _) | k
    · exact hupd_ne d _ _ (by intro h; cases h)
    · exact hupd_ne d _ _ (by intro h; cases h)
    · exact hupd_ne d _ _ (by intro h; cases h)
    · by_cases hk : k = B.tm.k₀
      · subst hk; rw [hupd_self d]
        change B.input.symm b :: (if h : B.tm.k₀ = B.tm.k₀ then _ else []) =
          if h : B.tm.k₀ = B.tm.k₀ then _ else []
        simp only [dite_true, List.map_cons]; rfl
      · rw [hupd_ne d _ _ (fun h => hk (Sum.inr.inj h))]
        change (if h : k = B.tm.k₀ then _ else []) = if h : k = B.tm.k₀ then _ else []
        simp only [hk, dite_false]
  have hupdInl : ∀ (d : DecidableEq (ExpAux ⊕ B.tm.K)) (a : ExpAux) (v inp rev len : List Bool)
      (bt : ∀ k : B.tm.K, List (B.tm.Γ k)),
      @Function.update (ExpAux ⊕ B.tm.K) (fun k => List (Sum.elim (fun _ => Bool) B.tm.Γ k)) d
        (expTapes B inp rev len bt) (.inl a) v =
      match a with
      | .inp => expTapes B v rev len bt
      | .rev => expTapes B inp v len bt
      | .len => expTapes B inp rev v bt := by
    intro d a v inp rev len bt; funext k; cases a <;> rcases k with (_ | _ | _) | k
    all_goals first
      | (exact hupd_self d _ _ _)
      | (exact hupd_ne d _ _ (by intro h; cases h))
  have hscan : ∀ inp rev len,
      Forced M (expStage B .scan inp rev len [])
        (expStage B .guess [] (inp.reverse ++ rev) (List.replicate inp.length true ++ len) []) (inp.length + 1) := by
    intro inp; induction inp with
    | nil =>
      intro rev len; refine Forced.one none fun ch => ?_
      change some _ = some _
      simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Sum.elim_inl, id_eq,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, List.reverse_nil,
        List.nil_append, List.length_nil, List.replicate_zero, Option.some.injEq]
      exact congrArg (TM2.Cfg.mk _ _) (hupdInl _ .inp [] [] rev len _)
    | cons b xs ih =>
      intro rev len
      have h1 : Forced M (expStage B .scan (b :: xs) rev len [])
          (expStage B .scan xs (b :: rev) (true :: len) []) 1 := by
        refine Forced.one none fun ch => ?_
        change some _ = some _
        simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Sum.elim_inl, id_eq,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
          Option.some.injEq]
        erw [hupdInl, hupdInl, hupdInl]; rfl
      have hjoin := h1.join (ih (b :: rev) (true :: len))
      rw [hrep xs.length len, Nat.add_comm 1] at hjoin
      simpa [List.reverse_cons, List.append_assoc, List.replicate_succ] using hjoin
  have hrest : ∀ rev arg,
      Forced M (expStage B .restore [] rev (List.replicate (rev.length + 0) true) arg)
        (expStage B .sep [] [] (List.replicate rev.length true) (rev.reverse ++ arg)) (rev.length + 1) := by
    intro rev; simp only [Nat.add_zero]
    suffices ∀ len arg, Forced M (expStage B .restore [] rev len arg)
        (expStage B .sep [] [] len (rev.reverse ++ arg)) (rev.length + 1) from this _
    induction rev with
    | nil =>
      intro len arg; refine Forced.one none fun _ => ?_
      change some _ = some _
      simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Sum.elim_inl, id_eq,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, List.reverse_nil,
        List.nil_append, Option.some.injEq]
      exact congrArg (TM2.Cfg.mk _ _) (hupdInl _ .rev [] [] [] len _)
    | cons b xs ih =>
      intro len arg
      have h1 : Forced M (expStage B .restore [] (b :: xs) len arg)
          (expStage B .restore [] xs len (b :: arg)) 1 := by
        refine Forced.one none fun _ => ?_
        change some _ = some _
        simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Sum.elim_inl, id_eq,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
          Option.some.injEq]
        erw [hupdInl]; exact congrArg (TM2.Cfg.mk _ _) (hupdArg _ [] xs len arg b)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h1.join (ih _ _)
  have hsep : ∀ len arg,
      Forced M (expStage B .sep [] [] len arg) (expStage B .writeLen [] [] len (false :: arg)) 1 := by
    intro len arg; refine Forced.one none fun _ => ?_
    change some _ = some _
    simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Option.some.injEq]
    exact congrArg (TM2.Cfg.mk _ _) (hupdArg _ [] [] len arg false)
  have hwlen : ∀ m arg,
      Forced M (expStage B .writeLen [] [] (List.replicate m true) arg)
        (StackPhaseLink.image (expBack B) (expTapes B [] [] [] (fun _ => []))
          (initList B.tm ((List.replicate m true ++ arg).map B.input.symm))) (m + 1) := by
    intro m; induction m with
    | zero =>
      intro arg; refine Forced.one none fun _ => ?_
      change some _ = some _
      simp only [List.replicate_zero, List.nil_append, M, expBranchMachine, expCtrlCode,
        TM2.stepAux, expTapes, Sum.elim_inl, id_eq, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, StackPhaseLink.image, expBack, Option.some.injEq]
      erw [hupdInl]; congr 1; funext k
      rcases k with (_ | _ | _) | k
      · rw [StackPhaseLink.place_other _ _ _ _ (by rintro ⟨_, h⟩; cases h)]; rfl
      · rw [StackPhaseLink.place_other _ _ _ _ (by rintro ⟨_, h⟩; cases h)]; rfl
      · rw [StackPhaseLink.place_other _ _ _ _ (by rintro ⟨_, h⟩; cases h)]; rfl
      · exact (StackPhaseLink.place_here (expBack B) (fun _ _ h => Sum.inr.inj h) _ _ k).symm
    | succ m ih =>
      intro arg
      have h1 : Forced M (expStage B .writeLen [] [] (true :: List.replicate m true) arg)
          (expStage B .writeLen [] [] (List.replicate m true) (true :: arg)) 1 := by
        refine Forced.one none fun _ => ?_
        change some _ = some _
        simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Sum.elim_inl, id_eq,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.some.injEq]
        erw [hupdInl]; exact congrArg (TM2.Cfg.mk _ _) (hupdArg _ [] [] (List.replicate m true) arg true)
      have hjoin := h1.join (ih (true :: arg))
      rw [hrep m arg, Nat.add_comm 1] at hjoin
      simpa [List.replicate_succ, List.cons_append] using hjoin
  have hver : ∀ inp : List Bool, ∃ d : M.Config,
      Forced M (StackPhaseLink.image (expBack B) (expTapes B [] [] [] (fun _ => []))
        (initList B.tm (inp.map B.input.symm))) d (V.clock.eval inp.length + 1) ∧
      d.l = none ∧ M.accept d.var = (V.generate inp).headD false := by
    intro inp
    let F := RawSATBatch.timedGenerator V
    obtain ⟨c, run, eq⟩ := TodaExistential.Timed.FiniteControl.realize F.tm F.inputAlphabet F.outputAlphabet inp
      (haltList F.tm ((V.generate inp).map F.outputAlphabet.symm)) (F.outputsFun inp)
    have hmid : Forced M (StackPhaseLink.image (expBack B) (expTapes B [] [] [] (fun _ => []))
          (initList B.tm (inp.map B.input.symm)))
        (StackPhaseLink.image (expBack B) (expTapes B [] [] [] (fun _ => [])) c) (V.clock.eval inp.length) :=
      Forced.map none (StackPhaseLink.image (expBack B) (expTapes B [] [] [] (fun _ => [])))
        (fun x y hs ch => by
          change TM2.step (M.instructions ch) _ = _
          exact StackPhaseLink.embed_step (expBack B) (fun _ _ h => Sum.inr.inj h) (fun _ => rfl)
            (expTapes B [] [] [] (fun _ => [])) B.tm.m (M.instructions ch) (fun _ => rfl) hs) run
    have hhalt : c.l = none := congrArg (fun d : F.tm.Cfg => d.l) eq
    have hout : (c.stk B.tm.k₁).map B.output = V.generate inp := by
      have ho := congrArg (fun d : F.tm.Cfg => d.stk F.tm.k₁) eq
      change (TodaExistential.Timed.FiniteControl.erase c).stk F.tm.k₁ = (haltList F.tm _).stk F.tm.k₁ at ho
      rw [BitMachineCompose.halt_at] at ho
      have hstk : c.stk B.tm.k₁ = (V.generate inp).map B.output.symm := by
        apply List.map_injective_iff.mpr (@Subtype.val_injective _ (fun z =>
          Sigma.mk F.tm.k₁ z ∈ TodaExistential.Timed.FiniteControl.pool F.tm F.inputAlphabet F.outputAlphabet))
        erw [List.map_map]
        exact ho
      rw [hstk, List.map_map]; simp
    let d : M.Config := ⟨none, .inl ((V.generate inp).head?),
      (StackPhaseLink.image (expBack B) (expTapes B [] [] [] (fun _ => [])) c).stk⟩
    refine ⟨d, hmid.join (Forced.one none fun _ => ?_), rfl, ?_⟩
    · have hpl := StackPhaseLink.place_here (expBack B) (fun _ _ h => Sum.inr.inj h)
          (expTapes B [] [] [] (fun _ => [])) c.stk B.tm.k₁
      have hpk : ((StackPhaseLink.image (expBack B) (expTapes B [] [] [] (fun _ => [])) c).stk (.inr B.tm.k₁)).head?.map B.output =
          (V.generate inp).head? := by
        change (StackPhaseLink.place (expBack B) (expTapes B [] [] [] (fun _ => [])) c.stk ((expBack B).slot B.tm.k₁)).head?.map B.output = _
        have hpl' : StackPhaseLink.place (expBack B) (expTapes B [] [] [] (fun _ => [])) c.stk ((expBack B).slot B.tm.k₁) =
            c.stk B.tm.k₁ := hpl
        erw [hpl']; exact List.head?_map.symm.trans (congrArg List.head? hout)
      rcases c with ⟨cl, cv, cs⟩
      dsimp only at hhalt hpk ⊢; subst cl
      change some (TM2.Cfg.mk none (Sum.inl (Option.map B.output _)) _) = some d
      exact congrArg (fun x => some (TM2.Cfg.mk none (Sum.inl x) _)) hpk
    · simp only [M, expBranchMachine, d]
      cases V.generate inp with
      | nil => rfl
      | cons hd _ => cases hd <;> rfl
  have hguess_r : ∀ (rev len arg ws : List Bool),
      Reach M (expStage B .guess [] rev len arg) (expStage B .guess [] rev len (ws.reverse ++ arg)) ws.length := by
    intro rev len arg ws; induction ws generalizing arg with
    | nil => exact ⟨0, le_rfl, .refl _⟩
    | cons b ws ih =>
      have h1 : Reach M (expStage B .guess [] rev len arg) (expStage B .guess [] rev len (b :: arg)) 1 := by
        refine Reach.one (some b) ?_
        change some _ = some _
        simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Option.some.injEq]
        exact congrArg (TM2.Cfg.mk _ _) (hupdArg _ [] rev len arg b)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h1.then_run (ih (b :: arg))
  have hguess_s : ∀ (n : Nat) (rev len arg : List Bool) (d : M.Config),
      NondeterministicTime.Run M.step (expStage B .guess [] rev len arg) n d →
      d.l = none → M.accept d.var = true →
      ∃ w : List Bool, Stops M (expStage B .restore [] rev len (w ++ arg)) := by
    intro n; induction n with
    | zero =>
      intro rev len arg d hr hh _; cases hr; cases hh
    | succ n ih =>
      intro rev len arg d hr hh ha
      cases hr with
      | step ch hmv tail =>
        cases ch with
        | none =>
          have heq : M.step none (expStage B .guess [] rev len arg) = some (expStage B .restore [] rev len arg) := rfl
          rw [heq] at hmv; obtain rfl := Option.some.inj hmv
          exact ⟨[], d, n, tail, hh, ha⟩
        | some b =>
          have heq : M.step (some b) (expStage B .guess [] rev len arg) =
              some (expStage B .guess [] rev len (b :: arg)) := by
            change some _ = some _
            simp only [M, expBranchMachine, expStage, expCtrlCode, TM2.stepAux, expTapes, Option.some.injEq]
            exact congrArg (TM2.Cfg.mk _ _) (hupdArg _ [] rev len arg b)
          rw [heq] at hmv; obtain rfl := Option.some.inj hmv
          obtain ⟨w, hw⟩ := ih rev len (b :: arg) d tail hh ha
          exact ⟨w ++ [b], by simpa [List.append_assoc] using hw⟩
  obtain ⟨Cp, kp, hCp⟩ := poly_le_two_pow V.clock
  let P : Polynomial Nat := C (kp + 2) * (wLen + X + C 4) + C (Cp + 10)
  refine ⟨P, M, fun x => ?_⟩
  have hst : M.start x = expStage B .scan x [] [] [] := by
    apply congrArg (TM2.Cfg.mk _ _); funext k
    rcases k with (_ | _ | _) | k
    · change x.map id = x; exact List.map_id x
    · rfl
    · rfl
    · by_cases hk : k = B.tm.k₀
      · subst hk; simp [expTapes, initList, M, expBranchMachine]
      · simp [expTapes, initList, hk, M, expBranchMachine]
  have hs0 := hscan x [] []; simp only [List.append_nil] at hs0
  constructor
  · intro hx
    obtain ⟨w, hwlen_le, hok⟩ := hcomplete x hx
    have hg := hguess_r x.reverse (List.replicate x.length true) [] w.reverse
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hg
    have hg1 : Reach M (expStage B .guess [] x.reverse (List.replicate x.length true) w)
        (expStage B .restore [] x.reverse (List.replicate x.length true) w) 1 := Reach.one none rfl
    have hr := hrest x.reverse w
    rw [List.length_reverse, List.reverse_reverse] at hr
    have hsp := hsep (List.replicate x.length true) (x ++ w)
    have hwl := hwlen x.length (false :: (x ++ w))
    have hfr_eq : List.replicate x.length true ++ false :: (x ++ w) = frame x w := by
      simp [frame, unary, List.append_assoc]
    rw [hfr_eq] at hwl
    obtain ⟨d, hvd, hd_h, hd_a⟩ := hver (frame x w)
    obtain ⟨steps, hsteps, hrun⟩ :=
      ((((hs0.reach.then_run hg).then_run hg1).then_run hr.reach).then_run hsp.reach).then_run (hwl.reach.then_run hvd.reach)
    rw [← hst] at hrun
    refine ⟨d, steps, hrun, hsteps.trans ?_, hd_h, hd_a.trans hok⟩
    have hfl : (frame x w).length ≤ 2 ^ (wLen.eval x.length + x.length + 3) := by
      simp only [frame, List.length_append, unary_length]
      have h1 : x.length + 1 ≤ 2 ^ (x.length + 1) := Nat.lt_two_pow_self.le
      have h2 : 2 ^ wLen.eval x.length ≤ 2 ^ (wLen.eval x.length + x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (x.length + 1) ≤ 2 ^ (wLen.eval x.length + x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 ^ (wLen.eval x.length + x.length + 3) = 4 * 2 ^ (wLen.eval x.length + x.length + 1) := by
        rw [show wLen.eval x.length + x.length + 3 = (wLen.eval x.length + x.length + 1) + 2 by omega, Nat.pow_add]; ring
      omega
    have hvc : V.clock.eval (frame x w).length ≤ Cp * (2 ^ (wLen.eval x.length + x.length + 4)) ^ kp := by
      refine (hCp _).trans (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left ?_ kp))
      have : 2 ^ (wLen.eval x.length + x.length + 4) = 2 * 2 ^ (wLen.eval x.length + x.length + 3) := Nat.pow_succ'
      have := Nat.one_le_two_pow (n := wLen.eval x.length + x.length + 3)
      omega
    rw [← Nat.pow_mul] at hvc
    have hCp2 : Cp + 8 ≤ 2 ^ (Cp + 8) := Nat.lt_two_pow_self.le
    set E := wLen.eval x.length + x.length + 4
    have hE1 : 1 ≤ E := by omega
    have hPe : P.eval x.length = (kp + 2) * E + (Cp + 10) := by
      simp [P, E]
    dsimp only; rw [hPe, Nat.pow_add]
    have h1 : x.length + 1 + w.length + 1 + (x.length + 1) + 1 + (x.length + 1 + 1) ≤ 8 * 2 ^ E := by
      have ha : x.length < 2 ^ E := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      have hb : w.length ≤ 2 ^ E := hwlen_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hc : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      omega
    have h2 : 2 ^ E ≤ 2 ^ ((kp + 2) * E) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h3 : 2 ^ (E * kp) ≤ 2 ^ ((kp + 2) * E) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h4 : 2 ^ (Cp + 8) ≤ 2 ^ (Cp + 10) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  · rintro ⟨d, steps, hrun, _, hd_h, hd_a⟩
    rw [hst] at hrun
    obtain ⟨d1, n1, hr1, h1h, h1a⟩ := hs0.sound ⟨d, steps, hrun, hd_h, hd_a⟩
    obtain ⟨w, hws⟩ := hguess_s n1 x.reverse (List.replicate x.length true) [] d1 hr1 h1h h1a
    rw [List.append_nil] at hws
    have hr := hrest x.reverse w; rw [List.length_reverse, List.reverse_reverse] at hr
    have hsp := hsep (List.replicate x.length true) (x ++ w)
    have hwl := hwlen x.length (false :: (x ++ w))
    have hfr_eq : List.replicate x.length true ++ false :: (x ++ w) = frame x w := by
      simp [frame, unary, List.append_assoc]
    rw [hfr_eq] at hwl
    obtain ⟨d2, hvd, h2h, h2a⟩ := hver (frame x w)
    have hfin := ((hvd.sound (hwl.sound (hsp.sound (hr.sound hws)))))
    have hacc := h2a.symm.trans (NondeterministicTime.Segment.final (M := M) h2h hfin)
    exact hsound x w hacc

end NPOracle.ReverseGame
