import Theoretical.LocalCert.LocalCertProtocolModel
import Theoretical.LocalCert.LocalCertCoupling
import Theoretical.LocalCert.LocalCertHash
import Theoretical.LocalCert.LocalCertAMAM
import Theoretical.Hierarchy.H2.H2LownessReplay

open scoped BigOperators

namespace NPOracle.LocalCert

open Polynomial BitEmit BitOracleTime BitOracleReplay
  SATQueryCertificate RawSATBatch ThresholdEncoding
  AdaptiveSATBlocks BinaryResidue H2Lowness ProjectionBucket MultiRoundSim
  TodaExistential.Timed

section MachineReplayBridge

private theorem advance_of_queryAt_none {M : Machine} {c : M.base.Cfg}
    (h : M.queryAt c = none) (b : Bool) :
    advance M c b = advance M c false := by
  obtain ⟨l, v, stk⟩ := c
  cases l with
  | none => rfl
  | some l =>
    simp only [Machine.queryAt, Option.bind_some] at h
    cases hc : M.calls l
    · simp only [advance, instruction, hc, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp [hc] at h

/-- Extract the subsequence of reply bits corresponding to actual oracle-call ticks. -/
private def compressReplies (M : Machine) : M.base.Cfg → List Bool → List Bool
  | _, [] => []
  | c, b :: bs =>
      match M.queryAt c with
      | some _ => b :: compressReplies M (advance M c b) bs
      | none => compressReplies M (advance M c b) bs

private def replyVec {T : Nat} (M : Machine) (inp : List Bool) (ans : Transcript T) (q : Nat) :
    Fin q → Bool :=
  fun i => (compressReplies M (initial M inp) (List.ofFn ans))[i.val]?.getD false

private theorem compressReplies_length_eq (M : Machine) :
    ∀ (c : M.base.Cfg) (bs : List Bool),
      (compressReplies M c bs).length =
        ∑ i : Fin bs.length,
          if (M.queryAt ((bs.take i.val).foldl (advance M) c)).isSome then 1 else 0
  | _, [] => by simp [compressReplies]
  | c, b :: bs => by
      have ih := compressReplies_length_eq M (advance M c b) bs
      rw [show (∑ i : Fin (b :: bs).length,
            if (M.queryAt (((b :: bs).take i.val).foldl (advance M) c)).isSome then 1 else 0) =
          (if (M.queryAt c).isSome then 1 else 0) +
            ∑ i : Fin bs.length,
              if (M.queryAt ((bs.take i.val).foldl (advance M) (advance M c b))).isSome then 1 else 0 from by
        rw [List.length_cons, Fin.sum_univ_succ]; rfl]
      rw [← ih, compressReplies]
      cases M.queryAt c <;> simp [Nat.add_comm]

private theorem compressReplies_length_take (M : Machine) (inp bs : List Bool) {k : Nat} (hk : k ≤ bs.length) :
    (compressReplies M (initial M inp) (bs.take k)).length =
      ∑ i : Fin k, if (M.queryAt (replay M inp (bs.take i.val))).isSome then 1 else 0 := by
  rw [compressReplies_length_eq]
  have hl : (bs.take k).length = k := List.length_take_of_le hk
  let e : Fin k ≃ Fin (bs.take k).length := finCongr hl.symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, finCongr_apply, Fin.val_cast, List.take_take, Nat.min_eq_left i.isLt.le, replay]; rfl

private theorem compressReplies_take_succ (M : Machine) (inp bs : List Bool) {k : Nat} (hk : k < bs.length) :
    (compressReplies M (initial M inp) (bs.take (k + 1))).length =
      (compressReplies M (initial M inp) (bs.take k)).length +
        if (M.queryAt (replay M inp (bs.take k))).isSome then 1 else 0 := by
  rw [compressReplies_length_take M inp bs hk, compressReplies_length_take M inp bs hk.le,
    Fin.sum_univ_castSucc]; rfl

private theorem query_eq_of_queryAt_some {M : Machine} {c : M.base.Cfg} {z : List Bool}
    (h : M.queryAt c = some z) : query M c = z := by
  obtain ⟨l, v, stk⟩ := c
  cases l with
  | none => cases h
  | some l =>
    simp only [Machine.queryAt, Option.bind_some] at h
    split at h
    · exact Option.some.inj h
    · cases h

private theorem eventCount_false {α : Type} [Fintype α] : eventCount α (fun _ => False) = 0 := by
  classical
  exact Finset.card_eq_zero.mpr (by ext; simp)

private theorem padTree_result_replay {Query : Type} {q : Nat} (d : Bool) (y : Bool) (claim : Fin q → Bool) :
    (replayTree claim (padTree d q (.result y : OracleDecision Query Bool))).2 = y ∧
    ∀ k : Fin q, ((replayTree claim (padTree d q (.result y : OracleDecision Query Bool))).1 k).1 = none := by
  induction q with
  | zero => simp [padTree, replayTree, evalTreeDet]
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => claim i.succ)
    exact ⟨h1, fun k => Fin.cases rfl h2 k⟩

private theorem padTree_replay_sound (M : Machine) :
    ∀ (bs : List Bool) (c : M.base.Cfg) (q : Nat),
      decisionDepth (machineDecision M c bs.length) ≤ q →
      let claim : Fin q → Bool := fun i => (compressReplies M c bs)[i.val]?.getD false
      let tr := replayTree claim (padTree false q (machineDecision M c bs.length))
      tr.2 = report M (bs.foldl (advance M) c) ∧
      (∀ (j : Nat) (hj : j < bs.length) (z : List Bool),
        let cj := (bs.take j).foldl (advance M) c
        M.queryAt cj = some z →
        ∃ hidx : (compressReplies M c (bs.take j)).length < q,
          tr.1 ⟨(compressReplies M c (bs.take j)).length, hidx⟩ = (some z, bs[j])) ∧
      (∀ k : Fin q, (compressReplies M c bs).length ≤ k.val → (tr.1 k).1 = none)
  | [], c, q, _ => by
      obtain ⟨h1, h2⟩ := padTree_result_replay (Query := List Bool) false (report M c) (fun _ : Fin q => false)
      exact ⟨h1, fun j hj => by simp at hj, fun k _ => h2 k⟩
  | b :: bs, c, q, hd => by
      simp only [List.length_cons, machineDecision] at hd ⊢
      cases hq : M.queryAt c with
      | none =>
        have hadv := advance_of_queryAt_none hq b
        simp only [hq, ← hadv] at hd ⊢
        obtain ⟨hout, htick, htail⟩ := padTree_replay_sound M bs (advance M c b) q hd
        have hcomp : compressReplies M c (b :: bs) = compressReplies M (advance M c b) bs := by
          simp [compressReplies, hq]
        refine ⟨by simpa [hcomp] using hout, fun j hj z hqz => ?_, fun k hk => by
          simpa [hcomp] using htail k (by simpa [hcomp] using hk)⟩
        cases j with
        | zero => simp [hq] at hqz
        | succ j =>
          have hj' : j < bs.length := Nat.lt_of_succ_lt_succ hj
          have hcomp' : compressReplies M c ((b :: bs).take (j + 1)) =
              compressReplies M (advance M c b) (bs.take j) := by
            simp [compressReplies, hq]
          simp only [hcomp', List.getElem_cons_succ]
          simpa [hcomp] using htick j hj' z (by simpa using hqz)
      | some z₀ =>
        simp only [hq, decisionDepth] at hd
        cases q with
        | zero => omega
        | succ q =>
          have hdb : decisionDepth (machineDecision M (advance M c b) bs.length) ≤ q := by
            cases b <;> omega
          obtain ⟨hout, htick, htail⟩ := padTree_replay_sound M bs (advance M c b) q hdb
          have hcomp : compressReplies M c (b :: bs) = b :: compressReplies M (advance M c b) bs := by
            simp [compressReplies, hq]
          have hclaim0 : (compressReplies M c (b :: bs))[0]?.getD false = b := by simp [hcomp]
          have hclaimS (i : Fin q) : (compressReplies M c (b :: bs))[i.succ.val]?.getD false =
              (compressReplies M (advance M c b) bs)[i.val]?.getD false := by simp [hcomp]
          have htr : replayTree (fun i : Fin (q + 1) => (compressReplies M c (b :: bs))[i.val]?.getD false)
              (padTree false (q + 1) (.ask z₀ fun b' => machineDecision M (advance M c b') bs.length)) =
              (Fin.cons (some z₀, b) (replayTree (fun i : Fin q => (compressReplies M (advance M c b) bs)[i.val]?.getD false)
                (padTree false q (machineDecision M (advance M c b) bs.length))).1,
               (replayTree (fun i : Fin q => (compressReplies M (advance M c b) bs)[i.val]?.getD false)
                (padTree false q (machineDecision M (advance M c b) bs.length))).2) := by
            simp only [padTree, replayTree, evalTreeDet, Fin.val_zero, hclaim0]
            have hf : (fun (i : Fin q) (_ : Option (List Bool)) =>
                  (compressReplies M c (b :: bs))[i.succ.val]?.getD false) =
                fun i _ => (compressReplies M (advance M c b) bs)[i.val]?.getD false :=
              funext fun i => funext fun _ => hclaimS i
            rw [hf]
          simp only
          rw [htr]
          refine ⟨hout, fun j hj z hqz => ?_, fun k hk => ?_⟩
          · cases j with
            | zero =>
              simp only [List.take_zero, List.foldl_nil, hq, Option.some.injEq] at hqz
              subst hqz
              refine ⟨by simp [compressReplies], by simp [compressReplies]⟩
            | succ j =>
              have hj' : j < bs.length := Nat.lt_of_succ_lt_succ hj
              have hcomp' : (compressReplies M c ((b :: bs).take (j + 1))).length =
                  (compressReplies M (advance M c b) (bs.take j)).length + 1 := by
                simp [compressReplies, hq]
              obtain ⟨hidx, heq⟩ := htick j hj' z (by simpa using hqz)
              refine ⟨by omega, ?_⟩
              have hfin : (⟨(compressReplies M c ((b :: bs).take (j + 1))).length, by omega⟩ : Fin (q + 1)) =
                  (⟨(compressReplies M (advance M c b) (bs.take j)).length, hidx⟩ : Fin q).succ := by
                ext; exact hcomp'
              dsimp only
              rw [hfin, Fin.cons_succ, List.getElem_cons_succ, heq]
          · rw [hcomp, List.length_cons] at hk
            rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
            · simp at hk
            · dsimp only; rw [Fin.cons_succ]
              exact htail k' (by simpa using hk)

private theorem padTree_replay_sound_len (M : Machine) (bs : List Bool) {T : Nat} (hT : bs.length = T)
    (c : M.base.Cfg) (q : Nat) (hd : decisionDepth (machineDecision M c T) ≤ q) :
    let claim : Fin q → Bool := fun i => (compressReplies M c bs)[i.val]?.getD false
    let tr := replayTree claim (padTree false q (machineDecision M c T))
    tr.2 = report M (bs.foldl (advance M) c) ∧
    (∀ (j : Nat) (hj : j < bs.length) (z : List Bool),
      let cj := (bs.take j).foldl (advance M) c
      M.queryAt cj = some z →
      ∃ hidx : (compressReplies M c (bs.take j)).length < q,
        tr.1 ⟨(compressReplies M c (bs.take j)).length, hidx⟩ = (some z, bs[j])) ∧
    (∀ k : Fin q, (compressReplies M c bs).length ≤ k.val → (tr.1 k).1 = none) := by
  subst hT; exact padTree_replay_sound M bs c q hd

private theorem honest_replies_exists (M : Machine) (m : Nat) (p : List Bool → ℝ) :
    ∀ (T : Nat) (c : M.base.Cfg) (q : Nat) (ks : Fin q → Fin (2 ^ m)),
      decisionDepth (machineDecision M c T) ≤ q →
      ∃ bs : List Bool, bs.length = T ∧
        ∀ i : Fin q,
          (compressReplies M c bs)[i.val]?.getD false =
            ((evalDisc m (pOpt p) ks (padTree false q (machineDecision M c T))).1 i).2
  | 0, c, q, ks, _ => by
      refine ⟨[], rfl, ?_⟩
      have h0 : ∀ (q : Nat) (ks : Fin q → Fin (2 ^ m)) (i : Fin q),
          false = ((evalDisc m (pOpt p) ks (padTree false q (.result (report M c)))).1 i).2 := by
        intro q
        induction q with
        | zero => intro _ i; exact i.elim0
        | succ q ih =>
          intro ks i
          refine Fin.cases ?_ (fun j => ih (fun r => ks r.succ) j) i
          simp only [padTree, evalDisc, evalTreeDet, Fin.cons_zero, discAnswer, pOpt]
          exact (@decide_eq_false _ (Classical.propDecidable _) (not_lt_of_ge (thresh_nonneg m (ks 0)))).symm
      exact h0 q ks
  | T + 1, c, q, ks, hd => by
      simp only [machineDecision] at hd ⊢
      cases hq : M.queryAt c with
      | none =>
        have hadv := advance_of_queryAt_none hq false
        simp only [hq] at hd ⊢
        obtain ⟨bs, hlen, hmatch⟩ := honest_replies_exists M m p T (advance M c false) q ks hd
        refine ⟨false :: bs, by simp [hlen], fun i => ?_⟩
        simpa [compressReplies, hq] using hmatch i
      | some z =>
        simp only [hq, decisionDepth] at hd
        cases q with
        | zero => omega
        | succ q =>
          let b := discAnswer m p (ks 0) z
          have hb_opt : discAnswer m (pOpt p) (ks 0) (some z) = b := rfl
          have hdb : decisionDepth (machineDecision M (advance M c b) T) ≤ q := by
            cases b <;> omega
          obtain ⟨bs, hlen, hmatch⟩ := honest_replies_exists M m p T (advance M c b) q
            (fun i => ks i.succ) hdb
          refine ⟨b :: bs, by simp [hlen], fun i => ?_⟩
          simp only [compressReplies, hq, padTree, evalDisc, evalTreeDet, hb_opt]
          refine Fin.cases (by simp) (fun j => ?_) i
          simpa [evalDisc, evalTreeDet, Fin.tail] using hmatch j

theorem replay_query_length_le (M : Machine) (inp bs : List Bool) :
    (query M (replay M inp bs)).length ≤ inp.length + bs.length * BitOracleRepeat.growth M := by
  have hstack (c : M.base.Cfg) (b : Bool) :
      ((advance M c b).stk M.queryStack).length ≤ (c.stk M.queryStack).length + BitOracleRepeat.growth M := by
    let O : List Bool → Bool := fun _ => b
    obtain ⟨l, v, stk⟩ := c
    cases l with
    | none => simp [advance]
    | some l =>
      have hstep : M.step O ⟨some l, v, stk⟩ = some (advance M ⟨some l, v, stk⟩ b) := by
        cases hc : M.calls l
        · simp only [Machine.step, advance, instruction, hc, Bool.false_eq_true, ↓reduceIte,
            Turing.FinTM2.step, Turing.TM2.step]; rfl
        · simp only [Machine.step, advance, instruction, hc, ↓reduceIte, O]
      have he : StateTransition.EvalsToInTime (M.step O) ⟨some l, v, stk⟩
          (some (advance M ⟨some l, v, stk⟩ b)) 1 := ⟨⟨1, hstep⟩, le_rfl⟩
      have hw := BitOracleRepeat.work_size M O (n := 1) ⟨he⟩ M.queryStack
      simpa using hw
  have hfold : ∀ (c : M.base.Cfg) (xs : List Bool),
      ((xs.foldl (advance M) c).stk M.queryStack).length ≤
        (c.stk M.queryStack).length + xs.length * BitOracleRepeat.growth M := by
    intro c xs
    induction xs generalizing c with
    | nil => simp
    | cons b xs ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have h1 := ih (advance M c b)
      have h2 := hstack c b
      omega
  unfold query replay
  rw [List.length_map]
  refine (hfold (initial M inp) bs).trans (Nat.add_le_add_right ?_ _)
  by_cases e : M.queryStack = M.base.k₀
  · rw [initial, e, BitMachineCompose.init_at, List.length_map]
  · rw [initial, BitMachineCompose.init_else _ _ e]; exact Nat.zero_le _

theorem answerWitCount_sum {ctx : List Bool → List Bool} {witLen : Nat → Nat}
    {ver outBit : List Bool → List Bool → Bool} (z : List Bool) :
    answerWitCount ctx witLen ver outBit z false +
      answerWitCount ctx witLen ver outBit z true = witCount witLen ver (ctx z) := by
  classical
  simp only [answerWitCount, witCount, eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hv : ver (ctx z) (List.ofFn w) = true <;> by_cases ho : outBit z (List.ofFn w) = true <;> simp [hv, ho]

theorem answerWitCount_le {ctx : List Bool → List Bool} {witLen : Nat → Nat}
    {ver outBit : List Bool → List Bool → Bool} (z : List Bool) (b : Bool) :
    answerWitCount ctx witLen ver outBit z b ≤ witCount witLen ver (ctx z) := by
  have := answerWitCount_sum (ctx := ctx) (witLen := witLen) (ver := ver) (outBit := outBit) z
  cases b <;> omega

theorem witCount_le_two_pow (witLen : Nat → Nat) (ver : List Bool → List Bool → Bool) (t : List Bool) :
    witCount witLen ver t ≤ 2 ^ witLen t.length :=
  (eventCount_le_card _).trans_eq (by simp [Transcript])

/-- Helper: `BitEmit` writer for `reqLower m kT U b = ((if b then kT else 2^m - kT) * U + (2^m - 1)) / 2^m`
stored in `lowBits (uW a)` assuming `U < 2 ^ uW a` and `kT < 2 ^ m`. -/
private theorem reqLower_writer {A : Type} {s : A → List Bool} {m kT uW U : A → Nat} {b : A → Bool}
    (hm : Counts s m) (huW : Counts s uW) (hb : Tests s b)
    (hkT : Writes s (fun a => lowBits (m a) (kT a))) (hkTfit : ∀ a, kT a < 2 ^ m a)
    (hU : Writes s (fun a => lowBits (uW a) (U a))) (hUfit : ∀ a, U a < 2 ^ uW a) :
    Writes s (fun a => lowBits (uW a) (reqLower (m a) (kT a) (U a) (b a))) := by
  let W (a : A) := m a + uW a + 1
  have hW : Counts s W := (hm.add huW).add (Counts.constant s 1)
  have h2m : Writes s (fun a => lowBits (W a) (2 ^ m a)) := two_pow_writer hW hm
  have hkTW : Writes s (fun a => lowBits (W a) (kT a)) := lowBits_resize hW hkT hkTfit
  have h1W : Writes s (fun a => lowBits (W a) 1) := lowBits_of_counts hW (Counts.constant s 1)
  have h2m_fit (a : A) : 2 ^ m a < 2 ^ W a := Nat.pow_lt_pow_right (by decide) (by dsimp [W]; omega)
  have hkT_fitW (a : A) : kT a < 2 ^ W a :=
    (hkTfit a).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [W]; omega))
  have h1_fitW (a : A) : 1 < 2 ^ W a := Nat.one_lt_two_pow (by dsimp [W]; omega)
  have hcomp : Writes s (fun a => lowBits (W a) (2 ^ m a - kT a)) :=
    WitnessBreakpoint.sub_bits hW h2m hkTW h2m_fit hkT_fitW
  have hnum : Writes s (fun a => lowBits (W a) (if b a then kT a else 2 ^ m a - kT a)) :=
    (Writes.branch hb hkTW hcomp).eq fun a => by cases b a <;> rfl
  have hUW : Writes s (fun a => lowBits (W a) (U a)) := lowBits_resize hW hU hUfit
  have hprod : Writes s (fun a => lowBits (W a) ((if b a then kT a else 2 ^ m a - kT a) * U a)) :=
    product_writer hW hnum hUW
  have hmask : Writes s (fun a => lowBits (W a) (2 ^ m a - 1)) :=
    WitnessBreakpoint.sub_bits hW h2m h1W h2m_fit h1_fitW
  have hsum : Writes s (fun a => lowBits (W a)
      ((if b a then kT a else 2 ^ m a - kT a) * U a + (2 ^ m a - 1))) :=
    sum_writer hW hprod hmask
  have hsum_fit (a : A) :
      (if b a then kT a else 2 ^ m a - kT a) * U a + (2 ^ m a - 1) < 2 ^ W a := by
    have hnl : (if b a then kT a else 2 ^ m a - kT a) ≤ 2 ^ m a := by
      cases b a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.sub_le _ _
      · simp only [↓reduceIte]; exact (hkTfit a).le
    have hpos : 0 < 2 ^ m a := Nat.two_pow_pos (m a)
    have hmul : (if b a then kT a else 2 ^ m a - kT a) * U a ≤ 2 ^ m a * U a :=
      Nat.mul_le_mul_right _ hnl
    have hlt : 2 ^ m a * (U a + 1) ≤ 2 ^ (m a + uW a) := by
      rw [pow_add]; exact Nat.mul_le_mul_left _ (hUfit a)
    have hlt2 : 2 ^ (m a + uW a) < 2 ^ W a := Nat.pow_lt_pow_right (by decide) (by dsimp [W]; omega)
    rw [Nat.mul_succ] at hlt
    omega
  have hsum2 : Writes s (fun a => lowBits (m a + (uW a + 1))
      ((if b a then kT a else 2 ^ m a - kT a) * U a + (2 ^ m a - 1))) :=
    hsum.eq fun a => by dsimp [W]; rw [Nat.add_assoc]
  have hshr : Writes s (fun a => lowBits (uW a + 1) (reqLower (m a) (kT a) (U a) (b a))) :=
    (lowBits_shr_writer hm (huW.add (Counts.constant s 1)) hsum2).eq fun _ => rfl
  exact lowBits_resize huW hshr fun a =>
    (reqLower_le_U (m a) ⟨kT a, hkTfit a⟩ (U a) (b a)).trans_lt (hUfit a) |>.trans
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem gs86Coins_mono {ℓ₁ ℓ₂ εDen δInv : Nat} (h : ℓ₁ ≤ ℓ₂) :
    gs86Coins ℓ₁ εDen δInv ≤ gs86Coins ℓ₂ εDen δInv := by
  unfold gs86Coins gs86TrialCoins gs86Dim
  have hd := Nat.mul_le_mul_left (gs86Exp εDen) h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hd hd) hd)

theorem gs86Proof_mono {ℓ₁ ℓ₂ εDen δInv : Nat} (h : ℓ₁ ≤ ℓ₂) :
    gs86Proof ℓ₁ εDen δInv ≤ gs86Proof ℓ₂ εDen δInv := by
  unfold gs86Proof gs86TrialProof gs86Dim
  have hd := Nat.mul_le_mul_left (gs86Exp εDen) h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 7 h) hd)

private theorem pad_prefix_eventCount {m n : Nat} (h : m ≤ n) (P : Transcript m → Prop) :
    eventCount (Transcript n) (fun t => P (padCoinPrefix h t)) * Fintype.card (Transcript m) =
      eventCount (Transcript m) P * Fintype.card (Transcript n) := by
  let e := padCoinPrefix_equiv m n h
  rw [← eventCount_equiv e, ← Fintype.card_congr e]
  have heq : (fun ab : Transcript m × Transcript (n - m) => P (padCoinPrefix h (e ab))) =
      fun ab => P ab.1 := funext fun ab => by
    have : padCoinPrefix h (e ab) = ab.1 := congrArg Prod.fst (e.left_inv ab)
    rw [this]
  rw [heq, eventCount_pair, Fintype.card_prod]
  have hsum : (∑ a : Transcript m, eventCount (Transcript (n - m)) (fun _ => P a)) =
      eventCount (Transcript m) P * Fintype.card (Transcript (n - m)) := by
    classical
    simp only [eventCount, Finset.card_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by by_cases hp : P a <;> simp [hp]
  rw [hsum]; ring

end MachineReplayBridge

section Corollary1

set_option maxHeartbeats 1600000 in
/-- **Corollary 1 (quantitative 4-message budget, §B.3)**:
Given a `LocalCertSystem L`, any target bit `target : Bool`, and polynomial parameter
schedules `εDen mPoly ηInv : Polynomial Nat` (with `4 ≤ εDen n` and `1 ≤ ηInv n`),
there exists a uniform clocked 4-message public-coin protocol `P : AMAMProtocol` such that
for every input `x : List Bool`, setting `q = S.queries.eval |x|`, `e_R = S.errProb x`,
`h_x = S.badProb x`, `ε = 1 / εDen |x|`, `Δ = 2^{-mPoly |x|}`, `η = 1 / ηInv |x|`:
- When `characteristic L x = target`:
  the outer bad-coin probability (no `y₁` with inner error `≤ η`) is at most `e_R + h_x + q Δ`,
  and `1 - amamValue P x ≤ e_R + h_x + q Δ + η ≤ e_R + h_x + 6 q ε + 4 q Δ + η`.
- When `characteristic L x ≠ target`:
  the outer bad-coin probability (some `y₁` with inner acceptance `> η`) is at most
  `e_R + h_x + 6 q ε + 3 q Δ`,
  and `amamValue P x ≤ e_R + h_x + 6 q ε + 3 q Δ + η ≤ e_R + h_x + 6 q ε + 4 q Δ + η`. -/
theorem localCert_corollary1_budget {L : List Bool → Prop} (S : LocalCertSystem L)
    (target : Bool) (εDen mPoly ηInv : Polynomial Nat)
    (hε : ∀ n, 4 ≤ εDen.eval n) (hη : ∀ n, 1 ≤ ηInv.eval n) :
    ∃ P : AMAMProtocol, ∀ x : List Bool,
      let q := S.queries.eval x.length
      let e_R := S.errProb x
      let h_x := S.badProb x
      let ε : ℝ := 1 / ↑(εDen.eval x.length)
      let Δ : ℝ := 1 / (2 : ℝ) ^ (mPoly.eval x.length)
      let η : ℝ := 1 / ↑(ηInv.eval x.length)
      (characteristic L x = target →
        (eventCount (Transcript (P.r₁.eval x.length)) (fun a₁ =>
          ¬ ∃ y₁, ηInv.eval x.length * eventCount (Transcript (P.r₂.eval x.length))
            (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) ≤
            Fintype.card (Transcript (P.r₂.eval x.length))) : ℝ) /
          (Fintype.card (Transcript (P.r₁.eval x.length)) : ℝ) ≤ e_R + h_x + (q : ℝ) * Δ ∧
        1 - amamValue P x ≤ e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η) ∧
      (characteristic L x ≠ target →
        (eventCount (Transcript (P.r₁.eval x.length)) (fun a₁ =>
          ∃ y₁, Fintype.card (Transcript (P.r₂.eval x.length)) <
            ηInv.eval x.length * eventCount (Transcript (P.r₂.eval x.length))
              (amamInnerAccepts P x a₁ y₁)) : ℝ) /
          (Fintype.card (Transcript (P.r₁.eval x.length)) : ℝ) ≤
          e_R + h_x + 6 * (q : ℝ) * ε + 3 * (q : ℝ) * Δ ∧
        amamValue P x ≤ e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η) := by
  classical
  -- Step 1: Uniform polynomial bounds on query, context, witness, and sub-protocol lengths.
  let maxQ : Polynomial Nat := 2 * X + 1 + S.coins + S.time * C (BitOracleRepeat.growth S.R)
  obtain ⟨Bctx, hBctx⟩ := S.ctx_writes.length.bound
  let maxCtx : Polynomial Nat := Bctx.comp maxQ
  obtain ⟨BupC, hBupC⟩ := S.upperAM.coins_counts.bound
  obtain ⟨BupP, hBupP⟩ := S.upperAM.proof_counts.bound
  let maxWit : Polynomial Nat := S.witLen.comp maxCtx
  let uBitsP : Polynomial Nat := maxWit + 1
  let δInvP : Polynomial Nat := C 2 * S.queries * ηInv
  let repF (n : Nat) : Nat := gs86Rep (δInvP.eval n)
  let upInP : Polynomial Nat := 2 * maxCtx + 1 + (εDen + 1)
  let upCF (n : Nat) : Nat := 2 * repF n * BupC.eval (upInP.eval n)
  let upPF (n : Nat) : Nat := 2 * repF n * BupP.eval (upInP.eval n)
  let gsCF (n : Nat) : Nat := gs86Coins (maxWit.eval n) (εDen.eval n) (δInvP.eval n)
  let gsPF (n : Nat) : Nat := gs86Proof (maxWit.eval n) (εDen.eval n) (δInvP.eval n)
  let stepCF (n : Nat) : Nat := upCF n + gsCF n
  let stepPF (n : Nat) : Nat := upPF n + gsPF n
  let r₁F (n : Nat) : Nat := S.coins.eval n + S.queries.eval n * mPoly.eval n
  let m₁F (n : Nat) : Nat := S.time.eval n + S.queries.eval n * uBitsP.eval n
  let r₂F (n : Nat) : Nat := S.queries.eval n * stepCF n
  let m₂F (n : Nat) : Nat := S.queries.eval n * stepPF n
  have hq_le (x : List Bool) (r : Transcript (S.coins.eval x.length)) {bs : List Bool}
      (hbs : bs.length ≤ S.time.eval x.length) :
      (query S.R (replay S.R (beforeInput x r) bs)).length ≤ maxQ.eval x.length := by
    refine (replay_query_length_le S.R (beforeInput x r) bs).trans ?_
    have hin : (beforeInput x r).length = 2 * x.length + 1 + S.coins.eval x.length := by
      simp [beforeInput, frame, unary_length]; omega
    have hm := Nat.mul_le_mul_right (BitOracleRepeat.growth S.R) hbs
    simp only [maxQ, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, eval_C]
    omega
  have hctx_le {n : Nat} {z : List Bool} (hz : z.length ≤ maxQ.eval n) :
      (S.ctx z).length ≤ maxCtx.eval n :=
    (hBctx z).trans (by rw [eval_comp]; exact nat_polynomial_eval_monotone Bctx hz)
  have hwit_le {n : Nat} {t : List Bool} (ht : t.length ≤ maxCtx.eval n) :
      S.witLen.eval t.length ≤ maxWit.eval n := by
    rw [eval_comp]; exact nat_polynomial_eval_monotone S.witLen ht
  have hupC_le {n : Nat} {t : List Bool} (ht : t.length ≤ maxCtx.eval n) :
      S.upperAM.ampCoins t.length (εDen.eval n) (δInvP.eval n) ≤ upCF n := by
    apply Nat.mul_le_mul_left
    refine (hBupC (t, εDen.eval n)).trans (nat_polynomial_eval_monotone BupC ?_)
    simp only [frame, List.length_append, unary_length, upInP, eval_add, eval_mul, eval_ofNat, eval_one]
    omega
  have hupP_le {n : Nat} {t : List Bool} (ht : t.length ≤ maxCtx.eval n) :
      S.upperAM.ampProof t.length (εDen.eval n) (δInvP.eval n) ≤ upPF n := by
    apply Nat.mul_le_mul_left
    refine (hBupP (t, εDen.eval n)).trans (nat_polynomial_eval_monotone BupP ?_)
    simp only [frame, List.length_append, unary_length, upInP, eval_add, eval_mul, eval_ofNat, eval_one]
    omega
  have hsizes : ∀ {Y : Type} {sy : Y → List Bool} {x : Y → List Bool},
      Writes sy x →
      Counts sy (fun y => r₁F (x y).length) ∧ Counts sy (fun y => m₁F (x y).length) ∧
      Counts sy (fun y => r₂F (x y).length) ∧ Counts sy (fun y => m₂F (x y).length) := by
    intro Y sy x hx
    have hn := hx.length
    have h2rep := (Counts.constant sy 2).mul ((Counts.constant sy 6).mul
      (((hn.eval δInvP).add (Counts.constant sy 1)).clog))
    have hupC := h2rep.mul ((hn.eval upInP).eval BupC)
    have hupP := h2rep.mul ((hn.eval upInP).eval BupP)
    obtain ⟨hgsC, hgsP⟩ := gs86_counts (hn.eval maxWit) (hn.eval εDen) (hn.eval δInvP)
    exact ⟨(hn.eval S.coins).add ((hn.eval S.queries).mul (hn.eval mPoly)),
      (hn.eval S.time).add ((hn.eval S.queries).mul (hn.eval uBitsP)),
      (hn.eval S.queries).mul (hupC.add hgsC),
      (hn.eval S.queries).mul (hupP.add hgsP)⟩
  obtain ⟨hr₁0, hm₁0, hr₂0, hm₂0⟩ := hsizes (Writes.input (id : List Bool → List Bool))
  obtain ⟨r₁P, hr₁P⟩ := unary_bound (f := r₁F) hr₁0
  obtain ⟨m₁P, hm₁P⟩ := unary_bound (f := m₁F) hm₁0
  obtain ⟨r₂P, hr₂P⟩ := unary_bound (f := r₂F) hr₂0
  obtain ⟨m₂P, hm₂P⟩ := unary_bound (f := m₂F) hm₂0
  -- Step 2: Define the exact unpadded per-slot and full verifier predicates.
  let slotOK (n : Nat) (z : List Bool) (hz : z.length ≤ maxQ.eval n) (b : Bool)
      (kT : Nat) (U : Nat)
      (sc : Transcript (stepCF n)) (sp : Transcript (stepPF n)) : Bool :=
    let t := S.ctx z
    let ℓ := S.witLen.eval t.length
    let ht := hctx_le hz
    let hℓ := hwit_le ht
    let cSp := readPair (m := upCF n) (n := gsCF n) sc
    let pSp := readPair (m := upPF n) (n := gsPF n) sp
    decide (1 ≤ U) && decide (U ≤ 2 ^ ℓ) &&
      S.upperAM.ampCheck t U (εDen.eval n) (δInvP.eval n)
        (padCoinPrefix (hupC_le ht) cSp.1) (padCoinPrefix (hupP_le ht) pSp.1) &&
      gs86Check ℓ (εDen.eval n) (δInvP.eval n) (reqLower (mPoly.eval n) kT U b)
        (fun w => S.ver t (List.ofFn w) && (S.outBit z (List.ofFn w) == b))
        (padCoinPrefix (gs86Coins_mono hℓ) cSp.2) (padCoinPrefix (gs86Proof_mono hℓ) pSp.2)
  let verify (x : List Bool) (a₁ : Transcript (r₁F x.length)) (y₁ : Transcript (m₁F x.length))
      (a₂ : Transcript (r₂F x.length)) (y₂ : Transcript (m₂F x.length)) : Bool :=
    let n := x.length
    let q := S.queries.eval n
    let T := S.time.eval n
    let spA := readPair (m := S.coins.eval n) (n := q * mPoly.eval n) a₁
    let spY := readPair (m := T) (n := q * uBitsP.eval n) y₁
    let inp := beforeInput x spA.1
    (report S.R (replay S.R inp (List.ofFn spY.1)) == target) &&
    (List.ofFn fun j : Fin T =>
      let pref := (List.ofFn spY.1).take j.val
      let cfg := replay S.R inp pref
      if (S.R.queryAt cfg).isSome then
        let idx := ∑ i : Fin j.val,
          if (S.R.queryAt (replay S.R inp ((List.ofFn spY.1).take i.val))).isSome then 1 else 0
        if hidx : idx < q then
          let i : Fin q := ⟨idx, hidx⟩
          let z := query S.R cfg
          have hz : z.length ≤ maxQ.eval n := hq_le x spA.1 (by
            simp only [pref, List.length_take, List.length_ofFn]; exact Nat.min_le_right _ _)
          let kT := fromBits (AdaptiveSATBlocks.readTable spA.2 i)
          let U := fromBits (AdaptiveSATBlocks.readTable spY.2 i)
          slotOK n z hz (spY.1 j) kT U
            (AdaptiveSATBlocks.readTable a₂ i) (AdaptiveSATBlocks.readTable y₂ i)
        else false
      else true).all id
  -- Step 3: Compile `verify` on padded inputs via `BitEmit`.
  let Dom := Σ x : List Bool,
    Transcript (r₁P.eval x.length) × Transcript (m₁P.eval x.length) ×
    Transcript (r₂P.eval x.length) × Transcript (m₂P.eval x.length)
  let src (a : Dom) :=
    frame a.1 (frame (List.ofFn a.2.1) (frame (List.ofFn a.2.2.1)
      (frame (List.ofFn a.2.2.2.1) (List.ofFn a.2.2.2.2))))
  have hslot_writer : ∀ {Y : Type} {sy : Y → List Bool} {n : Y → Nat} {z : Y → List Bool}
      (hz : ∀ y, (z y).length ≤ maxQ.eval (n y)) {b : Y → Bool}
      {kT U : Y → Nat}
      (sc : ∀ y, Transcript (stepCF (n y))) (sp : ∀ y, Transcript (stepPF (n y))),
      Counts sy n → Writes sy z → Tests sy b →
      Writes sy (fun y => lowBits (mPoly.eval (n y)) (kT y)) → (∀ y, kT y < 2 ^ mPoly.eval (n y)) →
      Writes sy (fun y => lowBits (uBitsP.eval (n y)) (U y)) → (∀ y, U y < 2 ^ uBitsP.eval (n y)) →
      Writes sy (fun y => List.ofFn (sc y)) → Writes sy (fun y => List.ofFn (sp y)) →
      Tests sy (fun y => slotOK (n y) (z y) (hz y) (b y) (kT y) (U y) (sc y) (sp y)) := by
    intro Y sy n z hz b kT U sc sp hn hzw hb hkT hkTf hU hUf hsc hsp
    have htW : Writes sy (fun y => S.ctx (z y)) := S.ctx_writes.pull z hzw
    have hℓ := htW.length.eval S.witLen
    have hεC := hn.eval εDen
    have hδC := hn.eval δInvP
    have hmC := hn.eval mPoly
    have huWC := hn.eval uBitsP
    have hmaxW := hn.eval maxWit
    have h2rep := (Counts.constant sy 2).mul ((Counts.constant sy 6).mul
      ((hδC.add (Counts.constant sy 1)).clog))
    have hupCF := h2rep.mul ((hn.eval upInP).eval BupC)
    have hupPF := h2rep.mul ((hn.eval upInP).eval BupP)
    obtain ⟨huc, hgc⟩ := Writes.blocks (n := fun y => gsCF (n y)) hupCF hsc
    obtain ⟨hup, hgp⟩ := Writes.blocks (n := fun y => gsPF (n y)) hupPF hsp
    obtain ⟨hupAC, hupAP⟩ := approxUpperBound_amp_counts S.upperAM htW hεC hδC
    obtain ⟨hgsAC, hgsAP⟩ := gs86_counts hℓ hεC hδC
    have huc' := prefix_writer hupAC (fun y => hupC_le (hctx_le (hz y))) _ huc
    have hup' := prefix_writer hupAP (fun y => hupP_le (hctx_le (hz y))) _ hup
    have hgc' := prefix_writer hgsAC (fun y => gs86Coins_mono (hwit_le (hctx_le (hz y)))) _ hgc
    have hgp' := prefix_writer hgsAP (fun y => gs86Proof_mono (hwit_le (hctx_le (hz y)))) _ hgp
    have hUge1 : Tests sy (fun y => decide (1 ≤ U y)) :=
      lowBits_le (lowBits_of_counts huWC (Counts.constant sy 1)) hU
        (fun y => Nat.one_lt_two_pow (by simp [uBitsP])) hUf
    have hUle2ℓ : Tests sy (fun y => decide (U y ≤ 2 ^ S.witLen.eval (S.ctx (z y)).length)) :=
      lowBits_le hU (two_pow_writer huWC hℓ) hUf
        (fun y => Nat.pow_lt_pow_right (by decide) (by
          have := hwit_le (hctx_le (hz y)); simp [uBitsP]; omega))
    have hreq := reqLower_writer hmC huWC hb hkT hkTf hU hUf
    have hreqf (y : Y) : reqLower (mPoly.eval (n y)) (kT y) (U y) (b y) < 2 ^ uBitsP.eval (n y) :=
      (reqLower_le_U _ ⟨kT y, hkTf y⟩ _ _).trans_lt (hUf y)
    have hgs := gs86Check_writer hℓ hεC hδC huWC hreq hreqf
      (fun y w => S.ver (S.ctx (z y)) (List.ofFn w) && (S.outBit (z y) (List.ofFn w) == b y))
      (fun u w hsu hw =>
        let hvt : Tests _ _ := S.ver_tests.pull (fun v => (S.ctx (z (u v)), List.ofFn (w v))) ((htW.pull u hsu).pair hw)
        let hot : Tests _ _ := S.outBit_tests.pull (fun v => (z (u v), List.ofFn (w v))) ((hzw.pull u hsu).pair hw)
        let hbu : Tests _ _ := hb.pull u hsu
        hvt.and ((hot.xor hbu).not.same fun v => by
          dsimp only; generalize S.outBit (z (u v)) (List.ofFn (w v)) = ov
          cases ov <;> cases b (u v) <;> rfl))
      _ hgc' _ hgp'
    have hguard := hUge1.and hUle2ℓ
    let Yg := {y : Y // (decide (1 ≤ U y) && decide (U y ≤ 2 ^ S.witLen.eval (S.ctx (z y)).length)) = true}
    have hupBranch : Tests (fun y : Yg => sy y.1)
        (fun y => slotOK (n y.1) (z y.1) (hz y.1) (b y.1) (kT y.1) (U y.1) (sc y.1) (sp y.1)) := by
      let hℓg : Counts (fun y : Yg => sy y.1) (fun y => S.witLen.eval (S.ctx (z y.1)).length) :=
        hℓ.reindex (fun y : Yg => y.1)
      let hεg : Counts (fun y : Yg => sy y.1) (fun y => εDen.eval (n y.1)) :=
        hεC.reindex (fun y : Yg => y.1)
      let hδg : Counts (fun y : Yg => sy y.1) (fun y => δInvP.eval (n y.1)) :=
        hδC.reindex (fun y : Yg => y.1)
      have hUsm : Writes (fun y : Yg => sy y.1) (fun y =>
          lowBits (S.witLen.eval (S.ctx (z y.1)).length + 1) (U y.1)) :=
        lowBits_resize (hℓg.add (Counts.constant _ 1)) (hU.reindex (fun y : Yg => y.1))
          (fun y => hUf y.1)
      have hup := approxUpperBound_amp_writer S.upperAM (htW.reindex (fun y : Yg => y.1)) hεg hδg hUsm
        (fun y => by have hp := y.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2)
        _ (huc'.reindex (fun y : Yg => y.1)) _ (hup'.reindex (fun y : Yg => y.1))
      have hgsg : Tests (fun y : Yg => sy y.1) _ := hgs.reindex (fun y : Yg => y.1)
      exact (hup.and hgsg).same fun y => by
        have hp := y.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        dsimp only [slotOK]; rw [decide_eq_true hp.1, decide_eq_true hp.2]; rfl
    have hfalseBranch : Tests (fun y : {y : Y // ¬ (decide (1 ≤ U y) && decide (U y ≤ 2 ^ S.witLen.eval (S.ctx (z y)).length)) = true} => sy y.1)
        (fun y => slotOK (n y.1) (z y.1) (hz y.1) (b y.1) (kT y.1) (U y.1) (sc y.1) (sp y.1)) :=
      (Tests.fixed _ false).same fun y => by
        have hy := y.2
        by_cases h1 : 1 ≤ U y.1
        · by_cases h2 : U y.1 ≤ 2 ^ S.witLen.eval (S.ctx (z y.1)).length
          · simp [h1, h2] at hy
          · simp [slotOK, h2]
        · simp [slotOK, h1]
    exact Writes.decideCases (p := fun y => (decide (1 ≤ U y) && decide (U y ≤ 2 ^ S.witLen.eval (S.ctx (z y)).length)) = true)
      (hguard.same fun _ => by simp) hupBranch hfalseBranch
  obtain ⟨V, hV⟩ : Tests src (fun a =>
      verify a.1 (padCoinPrefix (hr₁P _) a.2.1) (padCoinPrefix (hm₁P _) a.2.2.1)
        (padCoinPrefix (hr₂P _) a.2.2.2.1) (padCoinPrefix (hm₂P _) a.2.2.2.2)) := by
    obtain ⟨hx, hr1⟩ := read_frame (s := src) (w := fun a => a.1)
      (r := fun a => frame (List.ofFn a.2.1) (frame (List.ofFn a.2.2.1)
        (frame (List.ofFn a.2.2.2.1) (List.ofFn a.2.2.2.2)))) (Writes.input src)
    obtain ⟨ha10, hr2⟩ := read_frame (s := src) (w := fun a => List.ofFn a.2.1)
      (r := fun a => frame (List.ofFn a.2.2.1)
        (frame (List.ofFn a.2.2.2.1) (List.ofFn a.2.2.2.2))) hr1
    obtain ⟨hy10, hr3⟩ := read_frame (s := src) (w := fun a => List.ofFn a.2.2.1)
      (r := fun a => frame (List.ofFn a.2.2.2.1) (List.ofFn a.2.2.2.2)) hr2
    obtain ⟨ha20, hy20⟩ := read_frame (s := src) (w := fun a => List.ofFn a.2.2.2.1)
      (r := fun a => List.ofFn a.2.2.2.2) hr3
    obtain ⟨hcr1, hcm1, hcr2, hcm2⟩ := hsizes hx
    have ha1 := prefix_writer hcr1 (fun a => hr₁P _) _ ha10
    have hy1 := prefix_writer hcm1 (fun a => hm₁P _) _ hy10
    have ha2 := prefix_writer hcr2 (fun a => hr₂P _) _ ha20
    have hy2 := prefix_writer hcm2 (fun a => hm₂P _) _ hy20
    have hn := hx.length
    have hq := hn.eval S.queries
    have hT := hn.eval S.time
    have hm := hn.eval mPoly
    have huW := hn.eval uBitsP
    obtain ⟨hrR, hks⟩ := Writes.blocks (n := fun a => S.queries.eval a.1.length * mPoly.eval a.1.length)
      (hn.eval S.coins) ha1
    obtain ⟨hans, hUs⟩ := Writes.blocks (n := fun a => S.queries.eval a.1.length * uBitsP.eval a.1.length)
      hT hy1
    have hinp := hx.pair hrR
    have hrep0 : Tests src (fun a =>
        report S.R (replay S.R (beforeInput a.1 (readPair (padCoinPrefix (hr₁P a.1.length) a.2.1)).1)
          (List.ofFn (readPair (padCoinPrefix (hm₁P a.1.length) a.2.2.1)).1))) :=
      (Batch.result_writer S.R hinp hans true).eq fun _ => rfl
    have hrep : Tests src (fun a =>
        report S.R (replay S.R (beforeInput a.1 (readPair (padCoinPrefix (hr₁P a.1.length) a.2.1)).1)
          (List.ofFn (readPair (padCoinPrefix (hm₁P a.1.length) a.2.2.1)).1)) == target) :=
      (hrep0.xor (Tests.fixed src target)).not.same fun a => by
        generalize report S.R (replay S.R (beforeInput a.1 (readPair (padCoinPrefix (hr₁P a.1.length) a.2.1)).1)
          (List.ofFn (readPair (padCoinPrefix (hm₁P a.1.length) a.2.2.1)).1)) = rv
        cases rv <;> cases target <;> rfl
    let TT (a : Dom) := S.time.eval a.1.length
    have h2rep := (Counts.constant src 2).mul ((Counts.constant src 6).mul
      (((hn.eval δInvP).add (Counts.constant src 1)).clog))
    obtain ⟨hgsCF, hgsPF⟩ := gs86_counts (hn.eval maxWit) (hn.eval εDen) (hn.eval δInvP)
    have hstC : Counts src (fun a => stepCF a.1.length) :=
      (h2rep.mul ((hn.eval upInP).eval BupC)).add hgsCF
    have hstP : Counts src (fun a => stepPF a.1.length) :=
      (h2rep.mul ((hn.eval upInP).eval BupP)).add hgsPF
    have hall : Tests src (fun a =>
        let spA := readPair (padCoinPrefix (hr₁P a.1.length) a.2.1)
        let spY := readPair (padCoinPrefix (hm₁P a.1.length) a.2.2.1)
        let inp := beforeInput a.1 spA.1
        (List.ofFn fun j : Fin (TT a) =>
          let cfg := replay S.R inp ((List.ofFn spY.1).take j.val)
          if (S.R.queryAt cfg).isSome then
            let idx := ∑ i : Fin j.val,
              if (S.R.queryAt (replay S.R inp ((List.ofFn spY.1).take i.val))).isSome then 1 else 0
            if hidx : idx < S.queries.eval a.1.length then
              slotOK a.1.length (query S.R cfg) (hq_le a.1 spA.1 (by simp)) (spY.1 j)
                (fromBits (AdaptiveSATBlocks.readTable spA.2 ⟨idx, hidx⟩))
                (fromBits (AdaptiveSATBlocks.readTable spY.2 ⟨idx, hidx⟩))
                (AdaptiveSATBlocks.readTable (padCoinPrefix (hr₂P a.1.length) a.2.2.2.1) ⟨idx, hidx⟩)
                (AdaptiveSATBlocks.readTable (padCoinPrefix (hm₂P a.1.length) a.2.2.2.2) ⟨idx, hidx⟩)
            else false
          else true).all id) := by
      refine Tests.allBits hT _ ?_
      have colJ := Counts.column src TT
      have hpref := (hans.row TT).take colJ
      have hflag := Batch.history_flag S.R (hinp.row TT) hpref
      have hidx : Counts (rowInput src TT) (fun r =>
          ∑ i : Fin r.2.val,
            if (S.R.queryAt (replay S.R (beforeInput r.1.1 (readPair (padCoinPrefix (hr₁P _) r.1.2.1)).1)
              ((List.ofFn (readPair (padCoinPrefix (hm₁P _) r.1.2.2.1)).1).take i.val))).isSome then 1 else 0) :=
        colJ.filter _ (Batch.history_flag S.R ((hinp.row TT).row _)
          (((hans.row TT).row _).take (Counts.column _ _)))
      have hltQ := hidx.lt (hq.row TT)
      let innerFn (r : Rows TT) : Bool :=
        let spA := readPair (padCoinPrefix (hr₁P r.1.1.length) r.1.2.1)
        let spY := readPair (padCoinPrefix (hm₁P r.1.1.length) r.1.2.2.1)
        let inp := beforeInput r.1.1 spA.1
        let cfg := replay S.R inp ((List.ofFn spY.1).take r.2.val)
        let idx := ∑ i : Fin r.2.val,
          if (S.R.queryAt (replay S.R inp ((List.ofFn spY.1).take i.val))).isSome then 1 else 0
        if hidx : idx < S.queries.eval r.1.1.length then
          slotOK r.1.1.length (query S.R cfg)
            (hq_le r.1.1 spA.1 (by simp only [List.length_take, List.length_ofFn]; exact Nat.min_le_right _ _))
            (spY.1 r.2)
            (fromBits (AdaptiveSATBlocks.readTable spA.2 ⟨idx, hidx⟩))
            (fromBits (AdaptiveSATBlocks.readTable spY.2 ⟨idx, hidx⟩))
            (AdaptiveSATBlocks.readTable (padCoinPrefix (hr₂P r.1.1.length) r.1.2.2.2.1) ⟨idx, hidx⟩)
            (AdaptiveSATBlocks.readTable (padCoinPrefix (hm₂P r.1.1.length) r.1.2.2.2.2) ⟨idx, hidx⟩)
        else false
      have hinner : Tests (rowInput src TT) innerFn := by
        refine Writes.decideCases hltQ ?_ ((Tests.fixed _ false).same fun w => by
          dsimp only [innerFn]; rw [dite_eq_right w.2])
        let K := {r : Rows TT // (∑ i : Fin r.2.val,
          if (S.R.queryAt (replay S.R (beforeInput r.1.1 (readPair (padCoinPrefix (hr₁P r.1.1.length) r.1.2.1)).1)
            ((List.ofFn (readPair (padCoinPrefix (hm₁P r.1.1.length) r.1.2.2.1)).1).take i.val))).isSome then 1 else 0) <
          S.queries.eval r.1.1.length}
        let sK (w : K) := rowInput src TT w.1
        have hidxK : Counts sK _ := hidx.reindex (fun w : K => w.1)
        have hprefK := hpref.reindex (fun w : K => w.1)
        have hqz : Writes sK _ := (Batch.result_writer S.R ((hinp.row TT).reindex (fun w : K => w.1)) hprefK false).eq fun _ => rfl
        have hbK : Tests sK _ := Tests.digit ((hans.row TT).reindex (fun w : K => w.1)) (fun w => w.1.2)
          (colJ.reindex (fun w : K => w.1))
        have hksK := (Writes.subrow (m := fun w : K => S.queries.eval w.1.1.1.length)
          ((hm.row TT).reindex (fun w : K => w.1)) ((hks.row TT).reindex (fun w : K => w.1))
          (fun w => ⟨_, w.2⟩) hidxK).eq fun w => (lowBits_fromBits _).symm
        have hUK := (Writes.subrow (m := fun w : K => S.queries.eval w.1.1.1.length)
          ((huW.row TT).reindex (fun w : K => w.1)) ((hUs.row TT).reindex (fun w : K => w.1))
          (fun w => ⟨_, w.2⟩) hidxK).eq fun w => (lowBits_fromBits _).symm
        have hscK := Writes.subrow (m := fun w : K => S.queries.eval w.1.1.1.length)
          ((hstC.row TT).reindex (fun w : K => w.1)) ((ha2.row TT).reindex (fun w : K => w.1))
          (fun w => ⟨_, w.2⟩) hidxK
        have hspK := Writes.subrow (m := fun w : K => S.queries.eval w.1.1.1.length)
          ((hstP.row TT).reindex (fun w : K => w.1)) ((hy2.row TT).reindex (fun w : K => w.1))
          (fun w => ⟨_, w.2⟩) hidxK
        have hnK : Counts sK (fun w => w.1.1.1.length) := (hn.row TT).reindex (fun w : K => w.1)
        exact (hslot_writer (fun w => hq_le _ _ (by simp only [List.length_take, List.length_ofFn]; exact Nat.min_le_right _ _))
          _ _ hnK hqz hbK hksK (fun _ => fromBits_lt _)
          hUK (fun _ => fromBits_lt _) hscK hspK).same fun w => by
            dsimp only [innerFn]; rw [dite_eq_left w.2]
      exact (hflag.cond hinner (Tests.fixed _ true)).same fun r => by
        cases (S.R.queryAt (replay S.R (beforeInput r.1.1 (readPair (padCoinPrefix (hr₁P r.1.1.length) r.1.2.1)).1)
          ((List.ofFn (readPair (padCoinPrefix (hm₁P r.1.1.length) r.1.2.2.1)).1).take r.2.val))).isSome <;> rfl
    exact hrep.and hall
  -- Step 4: Prove the quantitative completeness and soundness bounds for `P`.
  let P : AMAMProtocol := ⟨r₁P, m₁P, r₂P, m₂P, V⟩
  refine ⟨P, fun x => ?_⟩
  let n := x.length
  let q := S.queries.eval n
  let T := S.time.eval n
  let m := mPoly.eval n
  let εD := εDen.eval n
  let ηI := ηInv.eval n
  let δI := δInvP.eval n
  have hε4 : 4 ≤ εD := hε n
  have hε1 : 1 ≤ εD := by omega
  have hη1 : 1 ≤ ηI := hη n
  have hq1 : 1 ≤ q := S.queries_pos n
  have hδ_eq : δI = 2 * q * ηI := by simp [δI, δInvP, q, ηI]
  let ε : ℝ := 1 / (εD : ℝ)
  let Δ : ℝ := 1 / (2 : ℝ) ^ m
  let η : ℝ := 1 / (ηI : ℝ)
  have hηpos : (0 : ℝ) < ηI := by exact_mod_cast hη1
  have hinner_iff (a₁ : Transcript (r₁P.eval n)) (y₁ : Transcript (m₁P.eval n))
      (a₂ : Transcript (r₂P.eval n)) :
      amamInnerAccepts P x a₁ y₁ a₂ ↔
        ∃ y₂ : Transcript (m₂F n),
          verify x (padCoinPrefix (hr₁P n) a₁) (padCoinPrefix (hm₁P n) y₁)
            (padCoinPrefix (hr₂P n) a₂) y₂ = true := by
    unfold amamInnerAccepts
    rw [(prefix_onto (hm₂P n)).exists]
    refine exists_congr fun y₂ => ?_
    have e := hV ⟨x, a₁, y₁, a₂, y₂⟩
    simp only [src] at e
    change V.generate (frame x _) = [true] ↔ _
    rw [e, List.cons.injEq]; simp
  let eA₁ : (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) ≃ Transcript (r₁F n) :=
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.piCongrRight fun _ => (fromBits_equiv m).symm).trans (tableEquiv q m))).trans
      (pairEquiv (S.coins.eval n) (q * m))
  let eA₂ : (Fin q → Transcript (stepCF n)) ≃ Transcript (r₂F n) := tableEquiv q (stepCF n)
  let eStep (k₁ k₂ : Nat) := pairEquiv k₁ k₂
  let BadOpt (o : Option (List Bool)) : Prop := ∃ z, o = some z ∧ S.Bad z
  -- Helper: expected-value consequence of an outer bad-event bound with inner threshold `η`.
  have hval_yes {B : ℝ}
      (hout : (eventCount (Transcript (P.r₁.eval n)) (fun a₁ =>
        ¬ ∃ y₁, ηI * eventCount (Transcript (P.r₂.eval n))
          (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) ≤
          Fintype.card (Transcript (P.r₂.eval n))) : ℝ) /
        (Fintype.card (Transcript (P.r₁.eval n)) : ℝ) ≤ B) :
      1 - amamValue P x ≤ B + η := by
    let C₁ := Fintype.card (Transcript (P.r₁.eval n))
    let C₂ := Fintype.card (Transcript (P.r₂.eval n))
    have hc1 : (0 : ℝ) < C₁ := by exact_mod_cast Fintype.card_pos (α := Transcript (P.r₁.eval n))
    have hc2 : (0 : ℝ) < C₂ := by exact_mod_cast Fintype.card_pos (α := Transcript (P.r₂.eval n))
    let bad₁ (a₁ : Transcript (P.r₁.eval n)) : Prop :=
      ¬ ∃ y₁, ηI * eventCount _ (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) ≤ C₂
    have hpt (a₁ : Transcript (P.r₁.eval n)) :
        (1 - η) * (if bad₁ a₁ then (0 : ℝ) else 1) ≤ amamBestInner P x a₁ := by
      by_cases hb : bad₁ a₁
      · rw [ite_eq_left hb, mul_zero]
        exact le_trans (div_nonneg (Nat.cast_nonneg _) hc2.le)
          (Finset.le_sup' (f := fun y₁ => amamInnerProb P x a₁ y₁) (Finset.mem_univ (fun _ => false)))
      · rw [ite_eq_right hb, mul_one]
        obtain ⟨y₁, hy₁⟩ := not_not.mp hb
        refine le_trans ?_ (Finset.le_sup' (f := fun y => amamInnerProb P x a₁ y) (Finset.mem_univ y₁))
        have hcomp := eventCount_compl (amamInnerAccepts P x a₁ y₁)
        have hR : (ηI : ℝ) * (eventCount _ (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) : ℝ) ≤ C₂ := by
          exact_mod_cast hy₁
        have hcR : (eventCount _ (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) : ℝ) +
            (eventCount _ (amamInnerAccepts P x a₁ y₁) : ℝ) = C₂ := by exact_mod_cast hcomp
        unfold amamInnerProb
        rw [le_div_iff₀ hc2]
        have : (eventCount _ (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) : ℝ) ≤ η * C₂ := by
          dsimp [η]; rw [one_div_mul_eq_div, le_div_iff₀ hηpos]; linarith
        nlinarith
    have hsum := Finset.sum_le_sum fun a₁ (_ : a₁ ∈ Finset.univ) => hpt a₁
    rw [← Finset.mul_sum] at hsum
    have hgood : ∑ a₁ : Transcript (P.r₁.eval n), (if bad₁ a₁ then (0 : ℝ) else 1) =
        (C₁ : ℝ) - (eventCount _ bad₁ : ℝ) := by
      have : ∀ a₁, (if bad₁ a₁ then (0 : ℝ) else 1) = 1 - (if bad₁ a₁ then 1 else 0) := fun a₁ => by split <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, eventCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, C₁]
    rw [hgood] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hc1.le
    rw [mul_div_assoc, sub_div, div_self hc1.ne'] at hdiv
    have hη1' : 0 ≤ 1 - η := by
      dsimp [η]; rw [sub_nonneg]; exact (div_le_one hηpos).mpr (by exact_mod_cast hη1)
    have hbnn : 0 ≤ (eventCount _ bad₁ : ℝ) / (C₁ : ℝ) := by positivity
    have hηnn : 0 ≤ η := by positivity
    change 1 - (∑ a₁, amamBestInner P x a₁) / (C₁ : ℝ) ≤ B + η
    nlinarith
  have hval_no {B : ℝ}
      (hout : (eventCount (Transcript (P.r₁.eval n)) (fun a₁ =>
        ∃ y₁, Fintype.card (Transcript (P.r₂.eval n)) <
          ηI * eventCount (Transcript (P.r₂.eval n))
            (amamInnerAccepts P x a₁ y₁)) : ℝ) /
        (Fintype.card (Transcript (P.r₁.eval n)) : ℝ) ≤ B) :
      amamValue P x ≤ B + η := by
    let C₁ := Fintype.card (Transcript (P.r₁.eval n))
    let C₂ := Fintype.card (Transcript (P.r₂.eval n))
    have hc1 : (0 : ℝ) < C₁ := by exact_mod_cast Fintype.card_pos (α := Transcript (P.r₁.eval n))
    have hc2 : (0 : ℝ) < C₂ := by exact_mod_cast Fintype.card_pos (α := Transcript (P.r₂.eval n))
    let bad₁ (a₁ : Transcript (P.r₁.eval n)) : Prop :=
      ∃ y₁, C₂ < ηI * eventCount _ (amamInnerAccepts P x a₁ y₁)
    have hpt (a₁ : Transcript (P.r₁.eval n)) :
        amamBestInner P x a₁ ≤ (if bad₁ a₁ then (1 : ℝ) else 0) + η := by
      refine Finset.sup'_le _ _ fun y₁ _ => ?_
      by_cases hb : bad₁ a₁
      · rw [ite_eq_left hb]
        have h1 : amamInnerProb P x a₁ y₁ ≤ 1 := (div_le_one hc2).mpr (by exact_mod_cast eventCount_le_card _)
        linarith [show (0 : ℝ) ≤ η by positivity]
      · rw [ite_eq_right hb, zero_add]
        have hle : ηI * eventCount _ (amamInnerAccepts P x a₁ y₁) ≤ C₂ :=
          Nat.le_of_not_lt fun hgt => hb ⟨y₁, hgt⟩
        have hR : (ηI : ℝ) * (eventCount _ (amamInnerAccepts P x a₁ y₁) : ℝ) ≤ C₂ := by exact_mod_cast hle
        unfold amamInnerProb; dsimp [η]
        rw [div_le_div_iff₀ hc2 hηpos]; linarith
    have hsum := Finset.sum_le_sum fun a₁ (_ : a₁ ∈ Finset.univ) => hpt a₁
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hc1.le
    rw [add_div, mul_div_cancel_left₀ _ hc1.ne'] at hdiv
    have hcnt : ∑ a₁ : Transcript (P.r₁.eval n), (if bad₁ a₁ then (1 : ℝ) else 0) =
        (eventCount _ bad₁ : ℝ) := by
      simp only [eventCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcnt] at hdiv
    change (∑ a₁, amamBestInner P x a₁) / (C₁ : ℝ) ≤ B + η
    linarith
  have hprefix_prob {a b : Nat} (hle : a ≤ b) (Q : Transcript a → Prop) :
      (eventCount (Transcript b) (fun t => Q (padCoinPrefix hle t)) : ℝ) /
        (Fintype.card (Transcript b) : ℝ) =
      (eventCount (Transcript a) Q : ℝ) / (Fintype.card (Transcript a) : ℝ) := by
    have ha : (0 : ℝ) < Fintype.card (Transcript a) := by exact_mod_cast Fintype.card_pos
    have hb : (0 : ℝ) < Fintype.card (Transcript b) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hb.ne' ha.ne']
    exact_mod_cast pad_prefix_eventCount hle Q
  have hcomb := localCert_budget_combine (e_R := S.errProb x) (h_x := S.badProb x) (q := q)
    (η := η) (show 0 ≤ ε by positivity) (show 0 ≤ Δ by positivity)
  have hcard_prod : (Fintype.card (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) : ℝ) =
      (Fintype.card (Transcript (S.coins.eval n)) : ℝ) * ((2 : ℝ) ^ m) ^ q := by
    simp [Fintype.card_fin]
  have hslot_pad {k : Nat} (hle : k ≤ stepCF n) (Q : Transcript k → Prop) (hQ : δI * eventCount _ Q ≤ Fintype.card _) :
      δI * eventCount (Transcript (stepCF n)) (fun t => Q (padCoinPrefix hle t)) ≤
        Fintype.card (Transcript (stepCF n)) :=
    RandomQuery.prefix_bound hle Q δI hQ
  have hslot_coord (i : Fin q) (Q : Transcript (stepCF n) → Prop)
      (hQ : δI * eventCount (Transcript (stepCF n)) Q ≤ Fintype.card (Transcript (stepCF n))) :
      δI * eventCount (Transcript (r₂F n)) (fun a₂ => Q (AdaptiveSATBlocks.readTable a₂ i)) ≤
        Fintype.card (Transcript (r₂F n)) := by
    have hR : (eventCount (Transcript (r₂F n)) (fun a₂ => Q (AdaptiveSATBlocks.readTable a₂ i)) : ℝ) /
        (Fintype.card (Transcript (r₂F n)) : ℝ) =
        (eventCount (Transcript (stepCF n)) Q : ℝ) / (Fintype.card (Transcript (stepCF n)) : ℝ) := by
      rw [← eventCount_equiv eA₂, ← Fintype.card_congr eA₂]
      let eI : (Transcript (stepCF n) × ({j : Fin q // j ≠ i} → Transcript (stepCF n))) ≃
          (Fin q → Transcript (stepCF n)) :=
        { toFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
          invFun := fun f => (f i, fun j => f j.1)
          left_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
          right_inv := fun f => funext fun j => by by_cases hj : j = i <;> simp [hj] }
      rw [← eventCount_equiv eI, ← Fintype.card_congr eI, Fintype.card_prod]
      have heqQ : (fun x : Transcript (stepCF n) × ({j : Fin q // j ≠ i} → Transcript (stepCF n)) =>
            Q (AdaptiveSATBlocks.readTable (eA₂ (eI x)) i)) = fun p => Q p.1 :=
        funext fun p => congrArg Q ((readTable_tableEquiv (eI p) i).trans (by simp [eI]))
      rw [heqQ, eventCount_pair (P := fun p : Transcript (stepCF n) × ({j : Fin q // j ≠ i} → Transcript (stepCF n)) => Q p.1)]
      simp only [show ∀ v, eventCount ({j : Fin q // j ≠ i} → Transcript (stepCF n)) (fun _ => Q v) =
          if Q v then Fintype.card ({j : Fin q // j ≠ i} → Transcript (stepCF n)) else 0 from
          fun v => by by_cases hv : Q v <;> simp [eventCount, hv],
        show (∑ v : Transcript (stepCF n), if Q v then Fintype.card ({j : Fin q // j ≠ i} → Transcript (stepCF n)) else 0) =
          eventCount (Transcript (stepCF n)) Q * Fintype.card ({j : Fin q // j ≠ i} → Transcript (stepCF n)) from by
            simp only [eventCount, Finset.card_filter, Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ => by by_cases hv : Q v <;> simp [hv]]
      have hp : (Fintype.card ({j : Fin q // j ≠ i} → Transcript (stepCF n)) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := {j : Fin q // j ≠ i} → Transcript (stepCF n))).ne'
      push_cast; field_simp
    have h1 : (0 : ℝ) < Fintype.card (Transcript (r₂F n)) := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card (Transcript (stepCF n)) := by exact_mod_cast Fintype.card_pos
    have hQ' : (δI : ℝ) * (eventCount _ Q : ℝ) ≤ (Fintype.card (Transcript (stepCF n)) : ℝ) := by exact_mod_cast hQ
    rw [div_eq_div_iff h1.ne' h2.ne'] at hR
    have h3 : (δI : ℝ) * (eventCount (Transcript (r₂F n)) (fun a₂ => Q (AdaptiveSATBlocks.readTable a₂ i)) : ℝ) ≤
        (Fintype.card (Transcript (r₂F n)) : ℝ) := by nlinarith
    exact_mod_cast h3
  have hslot_left {k : Nat} (hle : k ≤ upCF n) (Q : Transcript k → Prop)
      (hQ : δI * eventCount (Transcript k) Q ≤ Fintype.card (Transcript k)) :
      δI * eventCount (Transcript (stepCF n)) (fun sc => Q (padCoinPrefix hle (readPair sc).1)) ≤
        Fintype.card (Transcript (stepCF n)) := by
    rw [← eventCount_equiv (pairEquiv (upCF n) (gsCF n)), ← Fintype.card_congr (pairEquiv (upCF n) (gsCF n)),
      Fintype.card_prod]
    rw [show (fun p : Transcript (upCF n) × Transcript (gsCF n) =>
          Q (padCoinPrefix hle (readPair (pairEquiv (upCF n) (gsCF n) p)).1)) =
        fun p => Q (padCoinPrefix hle p.1) from funext fun p => by rw [readPair_pairEquiv]]
    rw [eventCount_pair (P := fun p : Transcript (upCF n) × Transcript (gsCF n) => Q (padCoinPrefix hle p.1))]
    have hconst : ∀ a, eventCount (Transcript (gsCF n)) (fun _ => Q (padCoinPrefix hle a)) =
        if Q (padCoinPrefix hle a) then Fintype.card (Transcript (gsCF n)) else 0 :=
      fun a => by by_cases h : Q (padCoinPrefix hle a) <;> simp [eventCount, h]
    simp only [hconst, show (∑ a : Transcript (upCF n), if Q (padCoinPrefix hle a) then Fintype.card (Transcript (gsCF n)) else 0) =
      eventCount (Transcript (upCF n)) (fun a => Q (padCoinPrefix hle a)) * Fintype.card (Transcript (gsCF n)) from by
        simp only [eventCount, Finset.card_filter, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by by_cases h : Q (padCoinPrefix hle a) <;> simp [h]]
    have hp := RandomQuery.prefix_bound hle Q δI hQ
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hp
  have hslot_right {k : Nat} (hle : k ≤ gsCF n) (Q : Transcript k → Prop)
      (hQ : δI * eventCount (Transcript k) Q ≤ Fintype.card (Transcript k)) :
      δI * eventCount (Transcript (stepCF n)) (fun sc => Q (padCoinPrefix hle (readPair sc).2)) ≤
        Fintype.card (Transcript (stepCF n)) := by
    rw [← eventCount_equiv (pairEquiv (upCF n) (gsCF n)), ← Fintype.card_congr (pairEquiv (upCF n) (gsCF n)),
      Fintype.card_prod]
    rw [show (fun p : Transcript (upCF n) × Transcript (gsCF n) =>
          Q (padCoinPrefix hle (readPair (pairEquiv (upCF n) (gsCF n) p)).2)) =
        fun p => Q (padCoinPrefix hle p.2) from funext fun p => by rw [readPair_pairEquiv]]
    rw [eventCount_pair (P := fun p : Transcript (upCF n) × Transcript (gsCF n) => Q (padCoinPrefix hle p.2))]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hp := RandomQuery.prefix_bound hle Q δI hQ
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hp
  constructor
  · -- Completeness (`characteristic L x = target`)
    intro htarg
    let badPair (a : Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) : Prop :=
      let tr := evalDisc m (pOpt S.p) a.2 (S.tree x a.1)
      tr.2 ≠ target ∨ ∃ i : Fin q, BadOpt (tr.1 i).1
    have hout : (eventCount (Transcript (P.r₁.eval n)) (fun a₁ =>
        ¬ ∃ y₁, ηI * eventCount (Transcript (P.r₂.eval n))
          (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) ≤
          Fintype.card (Transcript (P.r₂.eval n))) : ℝ) /
        (Fintype.card (Transcript (P.r₁.eval n)) : ℝ) ≤ S.errProb x + S.badProb x + (q : ℝ) * Δ := by
      have hbad_disc := disc_bad_event_bound m (padTree_validProb S.p_valid) (S.tree x) target BadOpt
        (S.errProb x) (S.badProb x)
        (by unfold LocalCertSystem.errProb; rw [htarg]) le_rfl
      rw [← hcard_prod] at hbad_disc
      refine le_trans ?_ (hbad_disc.trans_eq (by dsimp [Δ]; ring))
      have hev1 : eventCount (Transcript (r₁F n)) (fun a => badPair (eA₁.symm a)) =
          eventCount (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) badPair :=
        eventCount_equiv eA₁.symm badPair
      rw [← hev1, Fintype.card_congr eA₁, ← hprefix_prob (hr₁P n) (fun a => badPair (eA₁.symm a))]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (eventCount_mono fun a₁ ha₁ => ?_)) (by positivity)
      by_contra hgood
      apply ha₁
      obtain ⟨⟨r, ks⟩, hrks⟩ := eA₁.surjective (padCoinPrefix (hr₁P n) a₁)
      have hrpA : readPair (m := S.coins.eval n) (n := q * m) (padCoinPrefix (hr₁P n) a₁) =
          (r, tableEquiv q m fun k => (fromBits_equiv m).symm (ks k)) := by
        rw [← hrks]
        exact readPair_pairEquiv r (tableEquiv q m fun k => (fromBits_equiv m).symm (ks k))
      have hgood' : ¬ badPair (r, ks) := by rwa [← hrks, eA₁.symm_apply_apply] at hgood
      dsimp only [badPair] at hgood'
      push Not at hgood'
      obtain ⟨hout_ok, hall_good⟩ := hgood'
      -- Construct honest Merlin message `y₁ = (ans, U_honest)`.
      obtain ⟨bs, hbs_len, hbs_match⟩ := honest_replies_exists S.R m S.p T
        (initial S.R (beforeInput x r)) q ks (S.depth_le x r)
      let ans : Transcript T := fun j => bs[j.val]'(by omega)
      have hans_ofFn : List.ofFn ans = bs := List.ext_getElem (by simp [hbs_len]) fun i hi _ => by simp [ans]
      let canon := evalDisc m (pOpt S.p) ks (S.tree x r)
      have hrep_eq : replayTree (replyVec S.R (beforeInput x r) ans q) (S.tree x r) = canon := by
        apply replayTree_eq_of_eq_replies
        intro i; unfold replyVec; rw [hans_ofFn]; exact hbs_match i
      let Uhon (i : Fin q) : Nat :=
        match (canon.1 i).1 with
        | none => 1
        | some z => witCount S.witLen.eval S.ver (S.ctx z)
      have hUhon_pos (i : Fin q) : 1 ≤ Uhon i := by
        dsimp [Uhon]; cases hc : (canon.1 i).1 with
        | none => exact le_rfl
        | some z =>
          have hgz : S.Good z := by by_contra hnb; exact hall_good i ⟨z, hc, hnb⟩
          exact S.good_pos z hgz
      let jToU : Fin q → Transcript (uBitsP.eval n) := fun i t => (Uhon i).testBit t.val
      obtain ⟨y₁, hy₁⟩ := prefix_onto (hm₁P n)
        (pairEquiv T (q * uBitsP.eval n) (ans, tableEquiv q (uBitsP.eval n) jToU))
      refine ⟨y₁, ?_⟩
      -- For each `i : Fin q` that appears as a `some z` at some tick `j`, upper and lower checks each fail with prob `≤ 1 / δI`.
      let badUp (i : Fin q) (a₂ : Transcript (r₂F n)) : Prop :=
        match (canon.1 i).1 with
        | none => False
        | some z =>
          ∃ hz : z.length ≤ maxQ.eval n,
            ¬ ∃ py, S.upperAM.ampCheck (S.ctx z) (witCount S.witLen.eval S.ver (S.ctx z)) εD δI
              (padCoinPrefix (hupC_le (hctx_le hz)) (readPair (AdaptiveSATBlocks.readTable a₂ i)).1) py = true
      let badLo (i : Fin q) (a₂ : Transcript (r₂F n)) : Prop :=
        match (canon.1 i).1 with
        | none => False
        | some z =>
          ∃ hz : z.length ≤ maxQ.eval n,
            let b := (canon.1 i).2
            ¬ ∃ py, gs86Check (S.witLen.eval (S.ctx z).length) εD δI
              (reqLower m (ks i).val (witCount S.witLen.eval S.ver (S.ctx z)) b)
              (fun w => S.ver (S.ctx z) (List.ofFn w) && (S.outBit z (List.ofFn w) == b))
              (padCoinPrefix (gs86Coins_mono (hwit_le (hctx_le hz)))
                (readPair (AdaptiveSATBlocks.readTable a₂ i)).2) py = true
      have hsub_a₂ (a₂ : Transcript (r₂P.eval n)) :
          (¬ amamInnerAccepts P x a₁ y₁ a₂) →
          ∃ i : Fin q, badUp i (padCoinPrefix (hr₂P n) a₂) ∨ badLo i (padCoinPrefix (hr₂P n) a₂) := by
        intro hno
        by_contra hall_ok
        push Not at hall_ok
        apply hno
        rw [hinner_iff]
        let a2 := padCoinPrefix (hr₂P n) a₂
        have hstep_wit (i : Fin q) : ∃ sp : Transcript (stepPF n),
            ∀ (z : List Bool) (hz : z.length ≤ maxQ.eval n),
              (canon.1 i).1 = some z →
              slotOK n z hz (canon.1 i).2 (ks i).val (Uhon i)
                (AdaptiveSATBlocks.readTable a2 i) sp = true := by
          cases hc : (canon.1 i).1 with
          | none => exact ⟨fun _ => false, fun _ _ h => by simp at h⟩
          | some z =>
            by_cases hz0 : z.length ≤ maxQ.eval n
            · have hu := (hall_ok i).1; dsimp only [badUp] at hu; rw [hc] at hu; push Not at hu
              have hl := (hall_ok i).2; dsimp only [badLo] at hl; rw [hc] at hl; push Not at hl
              obtain ⟨pyU, hpyU⟩ := hu hz0
              obtain ⟨pyL, hpyL⟩ := hl hz0
              obtain ⟨pyU', hpyU'⟩ := prefix_onto (hupP_le (hctx_le hz0)) pyU
              obtain ⟨pyL', hpyL'⟩ := prefix_onto (gs86Proof_mono (hwit_le (hctx_le hz0))) pyL
              refine ⟨pairEquiv _ _ (pyU', pyL'), fun z' hz' heq => ?_⟩
              have : z = z' := Option.some.inj heq
              subst this
              simp only [slotOK, readPair_pairEquiv, hpyU', hpyL', Uhon, hc, Bool.and_eq_true,
                decide_eq_true_eq]
              exact ⟨⟨⟨by simpa [Uhon, hc] using hUhon_pos i, witCount_le_two_pow _ _ _⟩, hpyU⟩, hpyL⟩
            · exact ⟨fun _ => false, fun z' hz' heq => (hz0 ((Option.some.inj heq) ▸ hz')).elim⟩
        choose spf hspf using hstep_wit
        have hrpY : readPair (m := T) (n := q * uBitsP.eval n) (padCoinPrefix (hm₁P n) y₁) =
            (ans, tableEquiv q (uBitsP.eval n) jToU) := by
          rw [hy₁, readPair_pairEquiv]
        refine ⟨tableEquiv q (stepPF n) spf, ?_⟩
        simp only [verify, hrpA, hrpY, Bool.and_eq_true, beq_iff_eq,
          List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index, forall_apply_eq_imp_iff]
        obtain ⟨hrep_out, htick, _⟩ := padTree_replay_sound_len S.R bs hbs_len
          (initial S.R (beforeInput x r)) q (S.depth_le x r)
        refine ⟨?_, fun j => ?_⟩
        · rw [hans_ofFn]
          have h1 : report S.R (replay S.R (beforeInput x r) bs) =
              (replayTree (replyVec S.R (beforeInput x r) ans q) (S.tree x r)).2 := by
            unfold replyVec; rw [hans_ofFn]; exact hrep_out.symm
          rw [h1, hrep_eq, hout_ok]
        · cases hqj : S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take j.val)) with
          | none => simp
          | some z =>
            simp only [Option.isSome_some, ↓reduceIte]
            have hjt : j.val < bs.length := by rw [hbs_len]; exact j.isLt
            have hidx_eq : (∑ i : Fin j.val,
                if (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take i.val))).isSome then 1 else 0) =
                (compressReplies S.R (initial S.R (beforeInput x r)) (bs.take j.val)).length := by
              rw [hans_ofFn]
              exact (compressReplies_length_take S.R (beforeInput x r) bs hjt.le).symm
            obtain ⟨hidx_lt, hpair⟩ := htick j.val hjt z (by simpa only [hans_ofFn, replay] using hqj)
            rw [dite_eq_left (hidx_eq.trans_lt hidx_lt)]
            let i : Fin q := ⟨(compressReplies S.R (initial S.R (beforeInput x r)) (bs.take j.val)).length, hidx_lt⟩
            have hcan_i : canon.1 i = (some z, bs[j.val]'hjt) := by
              rw [← hrep_eq]; unfold replyVec; rw [hans_ofFn]; exact hpair
            have hqz : query S.R (replay S.R (beforeInput x r) ((List.ofFn ans).take j.val)) = z :=
              query_eq_of_queryAt_some hqj
            have hcan1 : (canon.1 i).1 = some z := by rw [hcan_i]
            have hcan2 : (canon.1 i).2 = ans j := by rw [hcan_i]
            have hfin_eq : (⟨∑ i : Fin j.val,
                if (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take i.val))).isSome then 1 else 0,
                hidx_eq.trans_lt hidx_lt⟩ : Fin q) = i := Fin.ext hidx_eq
            simp only [hfin_eq]
            have hk_eq : fromBits ((fromBits_equiv m).symm (ks i)) = (ks i).val :=
              congrArg Fin.val ((fromBits_equiv m).apply_symm_apply (ks i))
            have hU_eq : fromBits (jToU i) = Uhon i := by
              apply fromBits_testBit_inv
              have : Uhon i ≤ 2 ^ S.witLen.eval (S.ctx z).length := by
                simp [Uhon, hcan1, witCount_le_two_pow]
              exact this.trans_lt (Nat.pow_lt_pow_right (by decide) (by
                have hz := hq_le x r (bs := (List.ofFn ans).take j.val)
                  (by simp only [List.length_take, List.length_ofFn]; exact Nat.min_le_right _ _)
                rw [hqz] at hz
                have := hwit_le (hctx_le hz); simp [uBitsP]; omega))
            have hfb : fromBits (AdaptiveSATBlocks.readTable (tableEquiv q m fun k => (fromBits_equiv m).symm (ks k)) i) = (ks i).val := by
              rw [readTable_tableEquiv]; exact hk_eq
            have hfu : fromBits (AdaptiveSATBlocks.readTable (tableEquiv q (uBitsP.eval n) jToU) i) = Uhon i := by
              rw [readTable_tableEquiv]; exact hU_eq
            rw [hfb, hfu, ← hcan2]
            have hz1 : (query S.R (replay S.R (beforeInput x r) ((List.ofFn ans).take j.val))).length ≤ maxQ.eval n :=
              hq_le x r (bs := (List.ofFn ans).take j.val)
                (by simp only [List.length_take, List.length_ofFn]; exact Nat.min_le_right _ _)
            have hz2 : z.length ≤ maxQ.eval n := hqz ▸ hz1
            have hthis := hspf i z hz2 hcan1
            rw [readTable_tableEquiv spf i]
            have hslot : ∀ {z1 z2 : List Bool} (h1 : z1.length ≤ maxQ.eval n) (h2 : z2.length ≤ maxQ.eval n)
                b kT U sc sp, z1 = z2 → slotOK n z1 h1 b kT U sc sp = slotOK n z2 h2 b kT U sc sp := by
              rintro _ _ _ _ _ _ _ _ _ rfl; rfl
            exact (hslot hz1 hz2 _ _ _ _ _ hqz).trans hthis
      have hrate_up (i : Fin q) : δI * eventCount (Transcript (r₂F n)) (badUp i) ≤ Fintype.card (Transcript (r₂F n)) := by
        cases hc : (canon.1 i).1 with
        | none =>
          have : badUp i = fun _ => False := funext fun a => by dsimp only [badUp]; rw [hc]
          rw [this]; simp [eventCount]
        | some z =>
          by_cases hz : z.length ≤ maxQ.eval n
          · have hgz : S.Good z := by by_contra hnb; exact hall_good i ⟨z, hc, hnb⟩
            have hamp := (approxUpperBound_amplify S.upperAM (δInv := δI) ⟨z, hgz, rfl⟩ hε4
              (S.good_pos z hgz) (witCount_le_two_pow _ _ _)).1 le_rfl
            have hsub := hslot_coord i _ (hslot_left (hupC_le (hctx_le hz)) _ hamp)
            exact (Nat.mul_le_mul_left _ (eventCount_mono fun a2 h => by
              dsimp only [badUp] at h; rw [hc] at h; exact h.2)).trans hsub
          · have : badUp i = fun _ => False := funext fun _ => propext (by
              dsimp only [badUp]; rw [hc]; exact ⟨fun h => hz h.1, False.elim⟩)
            rw [this]; simp [eventCount]
      have hrate_lo (i : Fin q) : δI * eventCount (Transcript (r₂F n)) (badLo i) ≤ Fintype.card (Transcript (r₂F n)) := by
        cases hc : (canon.1 i).1 with
        | none =>
          have : badLo i = fun _ => False := funext fun a => by dsimp only [badLo]; rw [hc]
          rw [this]; simp [eventCount]
        | some z =>
          by_cases hz : z.length ≤ maxQ.eval n
          · have hgz : S.Good z := by by_contra hnb; exact hall_good i ⟨z, hc, hnb⟩
            have hmem_cnt : eventCount (Transcript (S.witLen.eval (S.ctx z).length))
                (fun w => (S.ver (S.ctx z) (List.ofFn w) && (S.outBit z (List.ofFn w) == (canon.1 i).2)) = true) =
                answerWitCount S.ctx S.witLen.eval S.ver S.outBit z (canon.1 i).2 := by
              unfold answerWitCount; congr 1; funext w; simp
            have hcb : (canon.1 i).2 = @decide (thresh m (ks i) < S.p z) (Classical.propDecidable _) := by
              -- Follow `evalDisc` along `S.tree x r`.
              have haux : ∀ {k : Nat} (tr0 : AdaptiveTree (Option (List Bool)) Bool k)
                  (ks0 : Fin k → Fin (2 ^ m)) (j : Fin k) (w : List Bool),
                  ((evalDisc m (pOpt S.p) ks0 tr0).1 j).1 = some w →
                  ((evalDisc m (pOpt S.p) ks0 tr0).1 j).2 =
                    @decide (thresh m (ks0 j) < S.p w) (Classical.propDecidable _) := by
                intro k tr0 ks0 j w
                induction tr0 with
                | leaf _ => exact j.elim0
                | query o next ih =>
                  refine Fin.cases ?_ (fun j' => ih _ (fun r => ks0 r.succ) j') j
                  intro ho
                  simp only [evalDisc, evalTreeDet, Fin.cons_zero] at ho ⊢
                  rw [ho]; rfl
              exact haux (S.tree x r) ks i z hc
            have hhon := honest_completeness_nat (m := m) (kT := ks i) (S.good_pos z hgz)
              (answerWitCount_le (outBit := S.outBit) z true)
            have hle_req : reqLower m (ks i).val (witCount S.witLen.eval S.ver (S.ctx z)) (canon.1 i).2 ≤
                answerWitCount S.ctx S.witLen.eval S.ver S.outBit z (canon.1 i).2 := by
              rw [S.good_prob z hgz] at hcb
              have hsum := answerWitCount_sum (ctx := S.ctx) (witLen := S.witLen.eval)
                (ver := S.ver) (outBit := S.outBit) z
              rw [hcb]
              dsimp only at hhon
              cases e : @decide (thresh m (ks i) < (answerWitCount S.ctx S.witLen.eval S.ver S.outBit z true : ℝ) /
                  (witCount S.witLen.eval S.ver (S.ctx z) : ℝ)) (Classical.propDecidable _)
              · rw [e] at hhon; simp only [Bool.false_eq_true, ↓reduceIte] at hhon ⊢; omega
              · rw [e] at hhon; simp only [↓reduceIte] at hhon ⊢; exact hhon
            have hamp := (gs86Check_correct (δInv := δI)
              (M := reqLower m (ks i).val (witCount S.witLen.eval S.ver (S.ctx z)) (canon.1 i).2) hε1
              (fun w => S.ver (S.ctx z) (List.ofFn w) && (S.outBit z (List.ofFn w) == (canon.1 i).2))).1
              (by rw [hmem_cnt]; exact hle_req)
            have hsub := hslot_coord i _ (hslot_right (gs86Coins_mono (hwit_le (hctx_le hz))) _ hamp)
            exact (Nat.mul_le_mul_left _ (eventCount_mono fun a2 h => by
              dsimp only [badLo] at h; rw [hc] at h; exact h.2)).trans hsub
          · have : badLo i = fun _ => False := funext fun _ => propext (by
              dsimp only [badLo]; rw [hc]; exact ⟨fun h => hz h.1, False.elim⟩)
            rw [this]; simp [eventCount]
      have hunion : δI * eventCount (Transcript (r₂F n)) (fun a2 => ∃ i : Fin q, badUp i a2 ∨ badLo i a2) ≤
          2 * q * Fintype.card (Transcript (r₂F n)) := by
        have h1 : eventCount (Transcript (r₂F n)) (fun a2 => ∃ i : Fin q, badUp i a2 ∨ badLo i a2) ≤
            ∑ i : Fin q, (eventCount _ (badUp i) + eventCount _ (badLo i)) := by
          refine (eventCount_union_fin _).trans (Finset.sum_le_sum fun i _ => ?_)
          have : eventCount (Transcript (r₂F n)) (fun a2 => badUp i a2 ∨ badLo i a2) ≤
              eventCount _ (badUp i) + eventCount _ (badLo i) := by
            simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun a2 _ => by by_cases h1 : badUp i a2 <;> by_cases h2 : badLo i a2 <;> simp [h1, h2]
          exact this
        refine (Nat.mul_le_mul_left _ h1).trans ?_
        rw [Finset.mul_sum]
        have hsum : ∑ i : Fin q, δI * (eventCount (Transcript (r₂F n)) (badUp i) + eventCount (Transcript (r₂F n)) (badLo i)) ≤
            ∑ _i : Fin q, (Fintype.card (Transcript (r₂F n)) + Fintype.card (Transcript (r₂F n))) :=
          Finset.sum_le_sum fun i _ => by rw [Nat.mul_add]; exact Nat.add_le_add (hrate_up i) (hrate_lo i)
        refine hsum.trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hη_unpad : ηI * eventCount (Transcript (r₂F n)) (fun a2 => ∃ i : Fin q, badUp i a2 ∨ badLo i a2) ≤
          Fintype.card (Transcript (r₂F n)) := by
        rw [hδ_eq, Nat.mul_assoc] at hunion
        exact Nat.le_of_mul_le_mul_left hunion (by omega)
      exact (Nat.mul_le_mul_left _ (eventCount_mono hsub_a₂)).trans
        (RandomQuery.prefix_bound (hr₂P n) _ ηI hη_unpad)
    exact ⟨hout, (hval_yes hout).trans hcomb.1⟩
  · -- Soundness (`characteristic L x ≠ target`)
    intro hntarg
    let badPair (a : Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) : Prop :=
      let tr := evalDisc m (pOpt S.p) a.2 (S.tree x a.1)
      tr.2 ≠ characteristic L x ∨ ∃ i : Fin q, BadOpt (tr.1 i).1
    let fuzzyPair (a : Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) : Prop :=
      ∃ i : Fin q, let o := ((evalDisc m (pOpt S.p) a.2 (S.tree x a.1)).1 i).1
        o.isSome = true ∧ IsFuzzyAt m (pOpt S.p) ε o (a.2 i)
    have hout : (eventCount (Transcript (P.r₁.eval n)) (fun a₁ =>
        ∃ y₁, Fintype.card (Transcript (P.r₂.eval n)) <
          ηI * eventCount (Transcript (P.r₂.eval n))
            (amamInnerAccepts P x a₁ y₁)) : ℝ) /
        (Fintype.card (Transcript (P.r₁.eval n)) : ℝ) ≤
        S.errProb x + S.badProb x + 6 * (q : ℝ) * ε + 3 * (q : ℝ) * Δ := by
      have hbad_disc := disc_bad_event_bound m (padTree_validProb S.p_valid) (S.tree x)
        (characteristic L x) BadOpt (S.errProb x) (S.badProb x) le_rfl le_rfl
      have hfuzz_disc : (eventCount (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) fuzzyPair : ℝ) /
          ((Fintype.card (Transcript (S.coins.eval n)) : ℝ) * ((2 : ℝ) ^ m) ^ q) ≤
          (q : ℝ) * (6 * ε + 2 * Δ) := by
        have hc : (0 : ℝ) < Fintype.card (Transcript (S.coins.eval n)) := by exact_mod_cast Fintype.card_pos
        rw [eventCount_pair, Nat.cast_sum, mul_comm (Fintype.card _ : ℝ), ← div_div, Finset.sum_div]
        have hper (r : Transcript (S.coins.eval n)) :=
          fuzzy_tree_bound m (pOpt S.p) (show 0 ≤ ε by positivity) (fun o => o.isSome = true) (S.tree x r)
        exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hper r) hc.le).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']
          dsimp [Δ]; ring)
      have hunion_pair : (eventCount (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m)))
          (fun a => badPair a ∨ fuzzyPair a) : ℝ) /
          (Fintype.card (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) : ℝ) ≤
          S.errProb x + S.badProb x + 6 * (q : ℝ) * ε + 3 * (q : ℝ) * Δ := by
        have hle : eventCount (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m)))
            (fun a => badPair a ∨ fuzzyPair a) ≤ eventCount _ badPair + eventCount _ fuzzyPair := by
          simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun a _ => by by_cases h1 : badPair a <;> by_cases h2 : fuzzyPair a <;> simp [h1, h2]
        rw [hcard_prod]
        have hd0 : (0 : ℝ) < (Fintype.card (Transcript (S.coins.eval n)) : ℝ) * ((2 : ℝ) ^ m) ^ q := by positivity
        calc
          _ ≤ ((eventCount _ badPair : ℝ) + (eventCount _ fuzzyPair : ℝ)) / _ :=
                div_le_div_of_nonneg_right (by exact_mod_cast hle) hd0.le
          _ = _ + _ := add_div _ _ _
          _ ≤ (S.errProb x + S.badProb x + (q : ℝ) / (2 : ℝ) ^ m) + (q : ℝ) * (6 * ε + 2 * Δ) :=
                add_le_add hbad_disc hfuzz_disc
          _ = _ := by dsimp [Δ]; ring
      refine le_trans ?_ hunion_pair
      have hev1 : eventCount (Transcript (r₁F n)) (fun a => badPair (eA₁.symm a) ∨ fuzzyPair (eA₁.symm a)) =
          eventCount (Transcript (S.coins.eval n) × (Fin q → Fin (2 ^ m))) (fun a => badPair a ∨ fuzzyPair a) :=
        eventCount_equiv eA₁.symm (fun a => badPair a ∨ fuzzyPair a)
      rw [← hev1, Fintype.card_congr eA₁,
          ← hprefix_prob (hr₁P n) (fun a => badPair (eA₁.symm a) ∨ fuzzyPair (eA₁.symm a))]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (eventCount_mono fun a₁ ⟨y₁, hy₁⟩ => ?_)) (by positivity)
      by_contra hgood
      obtain ⟨⟨r, ks⟩, hrks⟩ := eA₁.surjective (padCoinPrefix (hr₁P n) a₁)
      have hrpA : readPair (m := S.coins.eval n) (n := q * m) (padCoinPrefix (hr₁P n) a₁) =
          (r, tableEquiv q m fun k => (fromBits_equiv m).symm (ks k)) := by
        rw [← hrks]
        exact readPair_pairEquiv r (tableEquiv q m fun k => (fromBits_equiv m).symm (ks k))
      have hgood' : ¬ (badPair (r, ks) ∨ fuzzyPair (r, ks)) := by
        rwa [← hrks, eA₁.symm_apply_apply] at hgood
      dsimp only [badPair, fuzzyPair] at hgood'
      push Not at hgood'
      obtain ⟨⟨hout_ok, hall_good⟩, hno_fuzz⟩ := hgood'
      let spY := readPair (m := T) (n := q * uBitsP.eval n) (padCoinPrefix (hm₁P n) y₁)
      let ans := spY.1
      let Uclaim (i : Fin q) : Nat := fromBits (AdaptiveSATBlocks.readTable spY.2 i)
      let claim := replyVec S.R (beforeInput x r) ans q
      let canon := evalDisc m (pOpt S.p) ks (S.tree x r)
      obtain ⟨hrep_out, htick, htail⟩ := padTree_replay_sound_len S.R (List.ofFn ans) List.length_ofFn
        (initial S.R (beforeInput x r)) q (S.depth_le x r)
      have hrate_fail : ηI * eventCount (Transcript (P.r₂.eval n)) (amamInnerAccepts P x a₁ y₁) ≤
          Fintype.card (Transcript (P.r₂.eval n)) := by
        by_cases hrep_targ : report S.R (replay S.R (beforeInput x r) (List.ofFn ans)) = target
        · -- Since canonical outcome is `characteristic L x ≠ target`, `claim` differs from `canon.1 · |>.2`.
          have hne : claim ≠ fun i => (canon.1 i).2 := by
            intro heq
            have htr := replayTree_eq_of_eq_replies (S.tree x r)
              (fun i => discAnswer m (pOpt S.p) (ks i)) claim fun i => congrFun heq i
            have ho : (replayTree claim (S.tree x r)).2 = target := by
              change _ = report S.R (replay S.R (beforeInput x r) (List.ofFn ans)) at hrep_out
              exact hrep_out.trans hrep_targ
            rw [htr] at ho
            exact hntarg (hout_ok.symm.trans ho)
          obtain ⟨i₀, hi₀_ne, hi₀_pref⟩ := first_error_index hne
          have hq_eq := replayTree_query_eq_of_prefix (S.tree x r)
            (fun i => discAnswer m (pOpt S.p) (ks i)) claim i₀ hi₀_pref
          have hidx_lt : i₀.val < (compressReplies S.R (initial S.R (beforeInput x r)) (List.ofFn ans)).length := by
            by_contra hge
            have hnone := htail i₀ (Nat.le_of_not_lt hge)
            have hcn : (canon.1 i₀).1 = none := hq_eq.symm.trans hnone
            have hcl : claim i₀ = false := by
              unfold claim replyVec
              rw [List.getElem?_eq_none (by omega)]; rfl
            have haux : ∀ {k : Nat} (tr0 : AdaptiveTree (Option (List Bool)) Bool k)
                (ks0 : Fin k → Fin (2 ^ m)) (j : Fin k),
                ((evalDisc m (pOpt S.p) ks0 tr0).1 j).1 = none →
                ((evalDisc m (pOpt S.p) ks0 tr0).1 j).2 = false := by
              intro k tr0 ks0 j
              induction tr0 with
              | leaf _ => exact j.elim0
              | query o next ih =>
                refine Fin.cases ?_ (fun j' => ih _ (fun r => ks0 r.succ) j') j
                intro ho; simp only [evalDisc, evalTreeDet, Fin.cons_zero] at ho ⊢
                rw [ho]; unfold discAnswer pOpt
                exact @decide_eq_false _ (Classical.propDecidable _) (not_lt_of_ge (thresh_nonneg m (ks0 0)))
            exact hi₀_ne (hcl.trans (haux (S.tree x r) ks i₀ hcn).symm)
          -- Locate the exact tick `j₀ : Fin T` where `compressReplies` length jumps from `i₀` to `i₀ + 1`.
          have hex_j : ∃ j₀ : Fin T, (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take j₀.val))).isSome = true ∧
              (compressReplies S.R (initial S.R (beforeInput x r)) ((List.ofFn ans).take j₀.val)).length = i₀.val := by
            let hexN : ∃ k : Nat, k < T ∧
                i₀.val < (compressReplies S.R (initial S.R (beforeInput x r)) ((List.ofFn ans).take (k + 1))).length := by
              have hTpos : 0 < T := Nat.pos_of_ne_zero fun hT0 => by
                have hnil : List.ofFn ans = [] := List.eq_nil_of_length_eq_zero (by simp [hT0])
                rw [hnil] at hidx_lt; simp [compressReplies] at hidx_lt
              refine ⟨T - 1, by omega, ?_⟩
              rwa [Nat.sub_add_cancel hTpos, List.take_of_length_le (by simp)]
            let k₀ := Nat.find hexN
            obtain ⟨hk₀_lt, hk₀_gt⟩ := Nat.find_spec hexN
            have hk₀_le : (compressReplies S.R (initial S.R (beforeInput x r)) ((List.ofFn ans).take k₀)).length ≤ i₀.val := by
              rcases hk₀_eq : k₀ with _ | k'
              · simp [compressReplies]
              · by_contra hgt
                exact Nat.find_min hexN (by omega : k' < Nat.find hexN) ⟨by omega, Nat.lt_of_not_ge hgt⟩
            have hsl := compressReplies_take_succ S.R (beforeInput x r) (List.ofFn ans)
              (by rw [List.length_ofFn]; exact hk₀_lt)
            dsimp only [k₀] at hsl hk₀_le
            refine ⟨⟨Nat.find hexN, hk₀_lt⟩, ?_, ?_⟩
            · cases hf : (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take (Nat.find hexN)))).isSome
              · rw [hf] at hsl; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsl; omega
              · rfl
            · dsimp only
              cases hf : (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take (Nat.find hexN)))).isSome
              · rw [hf] at hsl; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsl; omega
              · rw [hf] at hsl; simp only [↓reduceIte] at hsl; omega
          obtain ⟨j₀, hj₀_q, hj₀_idx⟩ := hex_j
          obtain ⟨z₀, hz₀_eq⟩ := Option.isSome_iff_exists.mp hj₀_q
          obtain ⟨hidx0, hpair0⟩ := htick j₀.val (by simp) z₀ hz₀_eq
          have hi₀_fin : (⟨(compressReplies S.R (initial S.R (beforeInput x r)) ((List.ofFn ans).take j₀.val)).length, hidx0⟩ : Fin q) = i₀ :=
            Fin.ext hj₀_idx
          rw [hi₀_fin, List.getElem_ofFn] at hpair0
          have hcan_z : (canon.1 i₀).1 = some z₀ := by
            change ((evalTreeDet (fun i => discAnswer m (pOpt S.p) (ks i)) (S.tree x r)).1 i₀).1 = some z₀
            rw [← hq_eq]; exact congrArg Prod.fst hpair0
          have hcl_eq : claim i₀ = ans j₀ := by
            have haux : ∀ {k : Nat} (tr0 : AdaptiveTree (Option (List Bool)) Bool k)
                (cl : Fin k → Bool) (j : Fin k), ((replayTree cl tr0).1 j).2 = cl j := by
              intro k tr0 cl j; induction tr0 with
              | leaf _ => exact j.elim0
              | query _ _ ih => refine Fin.cases rfl (fun j' => ih _ (fun r => cl r.succ) j') j
            exact (haux (S.tree x r) claim i₀).symm.trans (congrArg Prod.snd hpair0)
          have hgz₀ : S.Good z₀ := by by_contra hnb; exact hall_good i₀ ⟨z₀, hcan_z, hnb⟩
          have hfar : 3 * ε < |S.p z₀ - thresh m (ks i₀)| := by
            have hnf := hno_fuzz i₀
            dsimp only [IsFuzzyAt, pOpt] at hnf
            rw [hcan_z] at hnf
            exact lt_of_not_ge (hnf rfl)
          have hcb : (canon.1 i₀).2 = @decide (thresh m (ks i₀) < S.p z₀) (Classical.propDecidable _) := by
            have haux : ∀ {k : Nat} (tr0 : AdaptiveTree (Option (List Bool)) Bool k)
                (ks0 : Fin k → Fin (2 ^ m)) (j : Fin k) (w : List Bool),
                ((evalDisc m (pOpt S.p) ks0 tr0).1 j).1 = some w →
                ((evalDisc m (pOpt S.p) ks0 tr0).1 j).2 =
                  @decide (thresh m (ks0 j) < S.p w) (Classical.propDecidable _) := by
              intro k tr0 ks0 j w
              induction tr0 with
              | leaf _ => exact j.elim0
              | query o next ih =>
                refine Fin.cases ?_ (fun j' => ih _ (fun r => ks0 r.succ) j') j
                intro ho; simp only [evalDisc, evalTreeDet, Fin.cons_zero] at ho ⊢; rw [ho]; rfl
            exact haux (S.tree x r) ks i₀ z₀ hcan_z
          have hqz₀ : query S.R (replay S.R (beforeInput x r) ((List.ofFn ans).take j₀.val)) = z₀ :=
            query_eq_of_queryAt_some hz₀_eq
          have hz₀_len : z₀.length ≤ maxQ.eval n := by
            have := hq_le x r (bs := (List.ofFn ans).take j₀.val)
              (by simp only [List.length_take, List.length_ofFn]; exact Nat.min_le_right _ _)
            rwa [hqz₀] at this
          have hidx_sum : (∑ i : Fin j₀.val,
              if (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take i.val))).isSome then 1 else 0) = i₀.val := by
            rw [← hj₀_idx]
            exact (compressReplies_length_take S.R (beforeInput x r) (List.ofFn ans)
              (by rw [List.length_ofFn]; exact j₀.isLt.le)).symm
          have hslot_of_acc (a₂ : Transcript (r₂P.eval n)) (ha₂ : amamInnerAccepts P x a₁ y₁ a₂) :
              ∃ sp : Transcript (stepPF n),
                slotOK n z₀ hz₀_len (ans j₀) (ks i₀).val (Uclaim i₀)
                  (AdaptiveSATBlocks.readTable (padCoinPrefix (hr₂P n) a₂) i₀) sp = true := by
            obtain ⟨y₂, hy₂⟩ := (hinner_iff a₁ y₁ a₂).mp ha₂
            simp only [verify, hrpA, Bool.and_eq_true, List.all_eq_true,
              List.mem_ofFn, id_eq, forall_exists_index, forall_apply_eq_imp_iff] at hy₂
            have hj := hy₂.2 j₀
            rw [show (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take j₀.val))).isSome = true from hj₀_q] at hj
            simp only [↓reduceIte] at hj
            split at hj
            · rename_i hlt_q
              have hf : (⟨∑ i : Fin j₀.val,
                  if (S.R.queryAt (replay S.R (beforeInput x r) ((List.ofFn ans).take i.val))).isSome then 1 else 0,
                  hlt_q⟩ : Fin q) = i₀ := Fin.ext hidx_sum
              have hk_eq : fromBits (AdaptiveSATBlocks.readTable (tableEquiv q m fun k => (fromBits_equiv m).symm (ks k)) i₀) = (ks i₀).val := by
                rw [readTable_tableEquiv]; exact congrArg Fin.val ((fromBits_equiv m).apply_symm_apply (ks i₀))
              rw [show (⟨_, hlt_q⟩ : Fin q) = i₀ from hf, hk_eq] at hj
              have hz1 : (query S.R (replay S.R (beforeInput x r) ((List.ofFn ans).take j₀.val))).length ≤ maxQ.eval n :=
                hq_le x r (bs := (List.ofFn ans).take j₀.val)
                  (by simp only [List.length_take, List.length_ofFn]; exact Nat.min_le_right _ _)
              have hslot : ∀ {z1 z2 : List Bool} (h1 : z1.length ≤ maxQ.eval n) (h2 : z2.length ≤ maxQ.eval n)
                  b kT U sc sp, z1 = z2 → slotOK n z1 h1 b kT U sc sp = slotOK n z2 h2 b kT U sc sp := by
                rintro _ _ _ _ _ _ _ _ _ rfl; rfl
              exact ⟨AdaptiveSATBlocks.readTable y₂ i₀, (hslot hz1 hz₀_len _ _ _ _ _ hqz₀).symm.trans hj⟩
            · cases hj
          have hη_le_δ : ηI ≤ δI := by rw [hδ_eq]; nlinarith
          by_cases hUok : 1 ≤ Uclaim i₀ ∧ Uclaim i₀ ≤ 2 ^ S.witLen.eval (S.ctx z₀).length
          · rw [S.good_prob z₀ hgz₀] at hfar hcb
            have hne' : ans j₀ ≠ @decide (thresh m (ks i₀) <
                (answerWitCount S.ctx S.witLen.eval S.ver S.outBit z₀ true : ℝ) /
                (witCount S.witLen.eval S.ver (S.ctx z₀) : ℝ)) (Classical.propDecidable _) := by
              rw [← hcl_eq, ← hcb]; exact hi₀_ne
            rcases first_error_soundness_nat (U := Uclaim i₀) (S.good_pos z₀ hgz₀)
                (answerWitCount_le (outBit := S.outBit) z₀ true) hε4 hfar (ans j₀) hne' with hup_no | ⟨_, hlo_no⟩
            · have hsnd := (approxUpperBound_amplify S.upperAM (δInv := δI) ⟨z₀, hgz₀, rfl⟩ hε4 hUok.1 hUok.2).2 hup_no
              have hsub := hslot_coord i₀ _ (hslot_left (hupC_le (hctx_le hz₀_len)) _ hsnd)
              have hsubP := RandomQuery.prefix_bound (hr₂P n) _ δI hsub
              refine (Nat.mul_le_mul_right _ hη_le_δ).trans ((Nat.mul_le_mul_left _ (eventCount_mono fun a₂ ha₂ => ?_)).trans hsubP)
              obtain ⟨sp, hsp⟩ := hslot_of_acc a₂ ha₂
              simp only [slotOK, Bool.and_eq_true] at hsp
              exact ⟨_, hsp.1.2⟩
            · have hmem_cnt : eventCount (Transcript (S.witLen.eval (S.ctx z₀).length))
                  (fun w => (S.ver (S.ctx z₀) (List.ofFn w) && (S.outBit z₀ (List.ofFn w) == ans j₀)) = true) =
                  if ans j₀ then answerWitCount S.ctx S.witLen.eval S.ver S.outBit z₀ true
                  else witCount S.witLen.eval S.ver (S.ctx z₀) -
                    answerWitCount S.ctx S.witLen.eval S.ver S.outBit z₀ true := by
                have hsum := answerWitCount_sum (ctx := S.ctx) (witLen := S.witLen.eval)
                  (ver := S.ver) (outBit := S.outBit) z₀
                have heq : eventCount (Transcript (S.witLen.eval (S.ctx z₀).length))
                    (fun w => (S.ver (S.ctx z₀) (List.ofFn w) && (S.outBit z₀ (List.ofFn w) == ans j₀)) = true) =
                    answerWitCount S.ctx S.witLen.eval S.ver S.outBit z₀ (ans j₀) := by
                  unfold answerWitCount; congr 1; funext w; simp
                rw [heq]; cases ans j₀ <;> simp
                omega
              have hsnd := (gs86Check_correct (δInv := δI)
                (M := reqLower m (ks i₀).val (Uclaim i₀) (ans j₀)) hε1
                (fun w => S.ver (S.ctx z₀) (List.ofFn w) && (S.outBit z₀ (List.ofFn w) == ans j₀))).2
                (by rw [hmem_cnt]; exact hlo_no)
              have hsub := hslot_coord i₀ _ (hslot_right (gs86Coins_mono (hwit_le (hctx_le hz₀_len))) _ hsnd)
              have hsubP := RandomQuery.prefix_bound (hr₂P n) _ δI hsub
              refine (Nat.mul_le_mul_right _ hη_le_δ).trans ((Nat.mul_le_mul_left _ (eventCount_mono fun a₂ ha₂ => ?_)).trans hsubP)
              obtain ⟨sp, hsp⟩ := hslot_of_acc a₂ ha₂
              simp only [slotOK, Bool.and_eq_true] at hsp
              exact ⟨_, hsp.2⟩
          · have : amamInnerAccepts P x a₁ y₁ = fun _ => False := by
              funext a₂; apply propext; refine iff_false_intro fun ha₂ => ?_
              obtain ⟨sp, hsp⟩ := hslot_of_acc a₂ ha₂
              simp only [slotOK, Bool.and_eq_true, decide_eq_true_eq] at hsp
              exact hUok hsp.1.1
            rw [this, eventCount_false]; simp
        · have : amamInnerAccepts P x a₁ y₁ = fun _ => False := by
            funext a₂; apply propext; refine iff_false_intro fun ha₂ => ?_
            obtain ⟨y₂, hy₂⟩ := (hinner_iff a₁ y₁ a₂).mp ha₂
            simp only [verify, hrpA, Bool.and_eq_true, beq_iff_eq] at hy₂
            exact hrep_targ hy₂.1
          rw [this, eventCount_false]; simp
      exact hy₁.not_ge hrate_fail
    exact ⟨hout, (hval_no hout).trans (by have := hcomb.2; linarith)⟩

/-- **Corollary 1 (complexity class consequence, §B.3)**:
If `S : LocalCertSystem L` satisfies `S.badProb x ≤ 1 / 12` for all sufficiently long inputs `x`,
then `L ∈ AM ∩ coAM` (unconditionally, via GS86 + BM88 + finite lookup table). -/
theorem localCert_corollary1_am_coam {L : List Bool → Prop} (S : LocalCertSystem L)
    (heventual : ∃ cut : Nat, ∀ x : List Bool, cut ≤ x.length → S.badProb x ≤ (1 / 12 : ℝ)) :
    InAMInterCoAM L := by
  obtain ⟨cut, hcut⟩ := heventual
  let εDen : Polynomial Nat := C 1000 * S.queries
  let mPoly : Polynomial Nat := C 1000 * S.queries
  let ηInv : Polynomial Nat := C 100
  have hε (n : Nat) : 4 ≤ εDen.eval n := by
    have := S.queries_pos n; simp [εDen]; omega
  have hη (n : Nat) : 1 ≤ ηInv.eval n := by simp [ηInv]
  have honeSide (target : Bool) : InAM (fun x => characteristic L x = target) := by
    obtain ⟨P, hP⟩ := localCert_corollary1_budget S target εDen mPoly ηInv hε hη
    let DomFull := Σ w : List Bool,
      Transcript (P.r₁.eval w.length) × Transcript (P.m₁.eval w.length) ×
      Transcript (P.r₂.eval w.length) × Transcript (P.m₂.eval w.length)
    let src (a : DomFull) := amamWord P a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
    obtain ⟨hw, _⟩ := read_frame (s := src) (w := fun a => a.1)
      (r := fun a => frame (List.ofFn a.2.1) (frame (List.ofFn a.2.2.1)
        (frame (List.ofFn a.2.2.2.1) (List.ofFn a.2.2.2.2)))) (Writes.input src)
    have hshort := hw.length.lt (Counts.constant src cut)
    have htab := (tests_finite_prefix (fun x => characteristic L x = target) cut).pull (fun a : DomFull => a.1) hw
    have horig := ((Writes.input src).map (g := P.V.generate) ⟨P.V, rfl⟩).equalWord (Writes.fixed _ [true])
    obtain ⟨W, hW⟩ := hshort.cond htab horig
    let Q : AMAMProtocol := ⟨P.r₁, P.m₁, P.r₂, P.m₂, W⟩
    refine amam_gap_to_am (eNum := 43) (eDen := 100) (by decide) ⟨Q, fun x => ?_⟩
    by_cases hs : x.length < cut
    · have hacc (a₁ y₁ a₂) : amamInnerAccepts Q x a₁ y₁ a₂ ↔ characteristic L x = target := by
        unfold amamInnerAccepts
        constructor
        · rintro ⟨y₂, hy₂⟩
          have e := hW ⟨x, a₁, y₁, a₂, y₂⟩
          simp only [src, decide_eq_true hs, ↓reduceIte] at e
          change W.generate (amamWord P x a₁ y₁ a₂ y₂) = [true] at hy₂
          rw [e, List.cons.injEq] at hy₂
          exact ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hy₂.1).2
        · intro hok
          refine ⟨fun _ => false, ?_⟩
          have e := hW ⟨x, a₁, y₁, a₂, fun _ => false⟩
          simp only [src, decide_eq_true hs, ↓reduceIte] at e
          change W.generate (amamWord P x a₁ y₁ a₂ (fun _ => false)) = [true]
          rw [e]
          exact congrArg (· :: []) ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨hs, hok⟩)
      constructor
      · intro hok
        have : (fun a₁ : Transcript (Q.r₁.eval x.length) =>
              ¬ ∃ y₁ : Transcript (Q.m₁.eval x.length),
                3 * eventCount (Transcript (Q.r₂.eval x.length)) (fun a₂ => ¬ amamInnerAccepts Q x a₁ y₁ a₂) ≤
                  Fintype.card (Transcript (Q.r₂.eval x.length))) =
            fun _ => False := funext fun a₁ => propext (iff_false_intro (not_not.mpr ⟨fun _ => false, by
              simp [hacc, hok, eventCount]⟩))
        rw [this]; simp [eventCount]
      · intro hnok
        have : (fun a₁ : Transcript (Q.r₁.eval x.length) =>
              ∃ y₁ : Transcript (Q.m₁.eval x.length),
                Fintype.card (Transcript (Q.r₂.eval x.length)) <
                  3 * eventCount (Transcript (Q.r₂.eval x.length)) (amamInnerAccepts Q x a₁ y₁)) =
            fun _ => False := funext fun a₁ => propext (iff_false_intro fun ⟨y₁, hy₁⟩ => by
              simp [hacc, hnok, eventCount] at hy₁)
        rw [this]; simp [eventCount]
    · have hge : cut ≤ x.length := Nat.le_of_not_lt hs
      have hacc (a₁ y₁ a₂) : amamInnerAccepts Q x a₁ y₁ a₂ ↔ amamInnerAccepts P x a₁ y₁ a₂ := by
        unfold amamInnerAccepts
        refine exists_congr fun y₂ => ?_
        have e := hW ⟨x, a₁, y₁, a₂, y₂⟩
        simp only [src, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte] at e
        change W.generate (amamWord P x a₁ y₁ a₂ y₂) = [true] ↔ _
        rw [e, List.cons.injEq]; simp
      have hq1 : 1 ≤ S.queries.eval x.length := S.queries_pos x.length
      have hqpos : (0 : ℝ) < S.queries.eval x.length := by exact_mod_cast hq1
      have hqε : (↑(S.queries.eval x.length) : ℝ) * (1 / ↑(εDen.eval x.length)) = 1 / 1000 := by
        simp only [εDen, eval_mul, eval_C, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hqpos.ne']
      have hpow : 1000 * S.queries.eval x.length ≤ 2 ^ (mPoly.eval x.length) := by
        have := Nat.lt_two_pow_self (n := mPoly.eval x.length)
        simp only [mPoly, eval_mul, eval_C] at this ⊢; omega
      have hqΔ : (↑(S.queries.eval x.length) : ℝ) * (1 / (2 : ℝ) ^ (mPoly.eval x.length)) ≤ 1 / 1000 := by
        have hpR : (1000 : ℝ) * (↑(S.queries.eval x.length) : ℝ) ≤ (2 : ℝ) ^ (mPoly.eval x.length) := by exact_mod_cast hpow
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (mPoly.eval x.length) := by positivity
        rw [mul_one_div, div_le_div_iff₀ h2p (by norm_num)]; linarith
      have hc1 : (0 : ℝ) < Fintype.card (Transcript (P.r₁.eval x.length)) := by exact_mod_cast Fintype.card_pos
      have herr : S.errProb x ≤ 1 / 3 := S.err_le_third x
      have hbad := hcut x hge
      obtain ⟨hyes, hno⟩ := hP x
      constructor
      · intro hok
        have hb := (hyes hok).1
        have hle43 : (eventCount (Transcript (Q.r₁.eval x.length)) (fun a₁ =>
              ¬ ∃ y₁ : Transcript (Q.m₁.eval x.length),
                3 * eventCount (Transcript (Q.r₂.eval x.length)) (fun a₂ => ¬ amamInnerAccepts Q x a₁ y₁ a₂) ≤
                  Fintype.card (Transcript (Q.r₂.eval x.length))) : ℝ) /
            (Fintype.card (Transcript (P.r₁.eval x.length)) : ℝ) ≤ 43 / 100 := by
          refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
            (eventCount_mono (Q := fun a₁ => ¬ ∃ y₁, ηInv.eval x.length *
              eventCount (Transcript (P.r₂.eval x.length)) (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) ≤
                Fintype.card (Transcript (P.r₂.eval x.length))) fun a₁ h₁ ⟨y₁, hy₁⟩ =>
              h₁ ⟨y₁, (Nat.mul_le_mul_left 3 (eventCount_mono (Q := fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂)
                  fun a₂ h2 h3 => h2 ((hacc a₁ y₁ a₂).mpr h3))).trans
                ((Nat.mul_le_mul_right _ (by decide : 3 ≤ 100)).trans (by simpa [ηInv] using hy₁))⟩)) hc1.le) ?_
          have : S.errProb x + S.badProb x + (↑(S.queries.eval x.length) : ℝ) * (1 / (2 : ℝ) ^ mPoly.eval x.length) ≤ 43 / 100 := by
            linarith [herr, hbad, hqΔ]
          exact hb.trans this
        rw [div_le_div_iff₀ hc1 (by norm_num), mul_comm _ (100 : ℝ)] at hle43
        exact_mod_cast hle43
      · intro hnok
        have hb := (hno hnok).1
        have hle43 : (eventCount (Transcript (Q.r₁.eval x.length)) (fun a₁ =>
              ∃ y₁ : Transcript (Q.m₁.eval x.length),
                Fintype.card (Transcript (Q.r₂.eval x.length)) <
                  3 * eventCount (Transcript (Q.r₂.eval x.length)) (amamInnerAccepts Q x a₁ y₁)) : ℝ) /
            (Fintype.card (Transcript (P.r₁.eval x.length)) : ℝ) ≤ 43 / 100 := by
          refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
            (eventCount_mono (Q := fun a₁ => ∃ y₁, Fintype.card (Transcript (P.r₂.eval x.length)) <
              ηInv.eval x.length * eventCount (Transcript (P.r₂.eval x.length)) (amamInnerAccepts P x a₁ y₁))
              fun a₁ ⟨y₁, hy₁⟩ =>
              ⟨y₁, by
                have hmono := eventCount_mono fun a₂ h2 => (hacc a₁ y₁ a₂).mp h2
                have h3 : 3 * eventCount _ (amamInnerAccepts Q x a₁ y₁) ≤ 100 * eventCount _ (amamInnerAccepts P x a₁ y₁) :=
                  (Nat.mul_le_mul_left 3 hmono).trans (Nat.mul_le_mul_right _ (by decide))
                simpa [ηInv] using hy₁.trans_le h3⟩)) hc1.le) ?_
          have : S.errProb x + S.badProb x +
              6 * (↑(S.queries.eval x.length) : ℝ) * (1 / ↑(εDen.eval x.length)) +
              3 * (↑(S.queries.eval x.length) : ℝ) * (1 / (2 : ℝ) ^ mPoly.eval x.length) ≤ 43 / 100 := by
            linarith [herr, hbad, hqε, hqΔ]
          exact hb.trans this
        rw [div_le_div_iff₀ hc1 (by norm_num), mul_comm _ (100 : ℝ)] at hle43
        exact_mod_cast hle43
  refine ⟨?_, ?_⟩
  · have h := honeSide true
    rwa [show (fun x => characteristic L x = true) = L from
      funext fun x => propext (@decide_eq_true_iff _ (Classical.propDecidable _))] at h
  · have h := honeSide false
    rwa [show (fun x => characteristic L x = false) = fun x => ¬ L x from
      funext fun x => propext (@decide_eq_false_iff_not _ (Classical.propDecidable _))] at h

end Corollary1

end NPOracle.LocalCert
