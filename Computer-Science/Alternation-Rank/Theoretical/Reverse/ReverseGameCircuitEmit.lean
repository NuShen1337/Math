import Theoretical.Reverse.ReverseGameEmit
import Theoretical.Reverse.ReverseGameR2Model
import Theoretical.Rank.ActualRankEncoding
import Theoretical.Rank.GlobalRankEncoding

namespace NPOracle.BitEmit

open ThresholdEncoding ActualRankEncoding SATQueryCertificate ReverseGame

variable {A : Type} {s : A → List Bool}

/-! ### Convenience wrappers -/

theorem Tests.evalCircuit {n : A → Nat}
    {C : ∀ a, BooleanCircuit (n a)} {x : ∀ a, Transcript (n a)}
    (hn : Counts s n)
    (hc : Writes s (fun a => encodeCircuit (C a)))
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => (C a).eval (x a)) :=
  ReverseGame.Tests.evalCircuit hn hc hx

theorem Writes.encodeCircuit_parts {n : A → Nat} {C : ∀ a, BooleanCircuit (n a)}
    (hc : Writes s (fun a => encodeCircuit (C a))) :
    Counts s (fun a => (C a).gateCount) ∧
    Counts s (fun a => (C a).output.val) ∧
    Writes s (fun a => encodeFields (fun i => encodeFormula ((C a).gate i))) := by
  have h1 : Writes s (fun a => unary (C a).gateCount ++
      (unary (C a).output.val ++ encodeFields (fun i => encodeFormula ((C a).gate i)))) :=
    hc.eq fun a => by simp [encodeCircuit, List.append_assoc]
  obtain ⟨hg, hr1⟩ := Writes.splitUnary h1
  obtain ⟨ho, hf⟩ := Writes.splitUnary hr1
  exact ⟨hg, ho, hf⟩

theorem Writes.readCircuit_eq_append {arity : Nat} {bits suf : List Bool} {C : BooleanCircuit arity}
    (h : readCircuit arity bits = some (C, suf)) :
    bits = encodeCircuit C ++ suf := by
  unfold readCircuit at h
  cases h1 : readUnary bits with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1, bind, Option.bind_some] at h
    cases h2 : readUnary p1.2 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2, Option.bind_some] at h
      split at h
      · rename_i hw
        have hb : bits = unary p1.1 ++ unary p2.1 ++ p2.2 := by
          rw [readUnary_eq_append h1, readUnary_eq_append h2, List.append_assoc]
        have hrc : readCircuit arity (unary p1.1 ++ unary p2.1 ++ p2.2) = some (C, suf) := by
          rw [← hb]; unfold readCircuit; simp only [h1, h2, hw, dite_true, bind, Option.bind_some]; exact h
        obtain ⟨_, hp⟩ := (readCircuit_parse_iff arity p1.1 p2.1 p2.2 suf).mp ⟨C, hrc⟩
        obtain ⟨C', hg', ho', haw', hrc'⟩ := parseStep_sound_circuit hw hp
        rw [hrc'] at hrc
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hrc)
        rw [hb, haw', ← hg', ← ho']
        simp [encodeCircuit, List.append_assoc]
      · cases h

theorem Writes.readCircuit_gateCount_lt {arity : Nat} {bits suf : List Bool} {C : BooleanCircuit arity}
    (h : readCircuit arity bits = some (C, suf)) :
    C.gateCount < bits.length ∧ suf.length ≤ bits.length := by
  have hb := readCircuit_eq_append h
  rw [hb]
  simp only [encodeCircuit, List.length_append, unary_length]
  omega

private def pOk (w : List Bool) : Bool := w.headD false
private def pDone (w : List Bool) : Nat := ((readUnary w.tail).map Prod.fst).getD 0
private def pPend (w : List Bool) : Nat := ((readUnary (((readUnary w.tail).map Prod.snd).getD [])).map Prod.fst).getD 0
private def pRem (w : List Bool) : List Bool := ((readUnary (((readUnary w.tail).map Prod.snd).getD [])).map Prod.snd).getD []

private theorem pOk_enc (ps : ParseState) : pOk (encodeParseState ps) = ps.ok := rfl
private theorem pDone_enc (ps : ParseState) : pDone (encodeParseState ps) = ps.done := by
  simp [pDone, encodeParseState, List.append_assoc]
private theorem pPend_enc (ps : ParseState) : pPend (encodeParseState ps) = ps.pending := by
  simp [pPend, encodeParseState, List.append_assoc]
private theorem pRem_enc (ps : ParseState) : pRem (encodeParseState ps) = ps.rem := by
  simp [pRem, encodeParseState, List.append_assoc]

theorem Writes.parseStep_iter {arity count : A → Nat} {bs : A → List Bool}
    (har : Counts s arity) (hc : Counts s count) (hbs : Writes s bs) :
    Tests s (fun a => ((parseStep (arity a) (count a))^[ (bs a).length ] ⟨true, 0, 0, bs a⟩).ok) ∧
    Counts s (fun a => ((parseStep (arity a) (count a))^[ (bs a).length ] ⟨true, 0, 0, bs a⟩).done) ∧
    Counts s (fun a => ((parseStep (arity a) (count a))^[ (bs a).length ] ⟨true, 0, 0, bs a⟩).pending) ∧
    Writes s (fun a => ((parseStep (arity a) (count a))^[ (bs a).length ] ⟨true, 0, 0, bs a⟩).rem) := by
  let st : A → Nat → List Bool := fun a i =>
    encodeParseState ((parseStep (arity a) (count a))^[i] ⟨true, 0, 0, bs a⟩)
  have hstart : Writes s (fun a => st a 0) :=
    (Tests.fixed s true).cons (((Counts.constant s 0).unary.append (Counts.constant s 0).unary).append hbs)
  have hcap : Counts s (fun a => 3 * count a + (bs a).length + 3) :=
    ((Counts.constant s 3).mul hc |>.add hbs.length).add (Counts.constant s 3)
  have hrun : Writes s (fun a => st a (bs a).length) := by
    refine Writes.boundedSteps hbs.length hcap st hstart (fun u src _ hold => ?_) (fun a i _ => ?_)
    · have har' := har.pull Sigma.fst src
      have hc' := hc.pull Sigma.fst src
      have hok : Tests u (fun z => pOk (st z.1 z.2.val)) := hold.head
      have hbody := hold.tail
      have hdone : Counts u (fun z => pDone (st z.1 z.2.val)) := hbody.readUnary_val
      have hr1 := hbody.readUnary_rest
      have hpend : Counts u (fun z => pPend (st z.1 z.2.val)) := hr1.readUnary_val
      have hrem : Writes u (fun z => pRem (st z.1 z.2.val)) := hr1.readUnary_rest
      have failW : Writes u (fun _ => encodeParseState ⟨false, 0, 0, []⟩) := Writes.fixed u _
      have hp0 := hpend.equal (Counts.constant u 0)
      have hdlt := hdone.lt hc'
      have hopen : Writes u (fun z => encodeParseState ⟨true, pDone (st z.1 z.2.val) + 1, 1, pRem (st z.1 z.2.val)⟩) :=
        (Tests.fixed u true).cons (((hdone.add (Counts.constant u 1)).unary.append (Counts.constant u 1).unary).append hrem)
      have onPend0 := Writes.branch hdlt hopen hold
      have hp1 := hpend.sub (Counts.constant u 1)
      have hmaxW := har'.add (hdone.sub (Counts.constant u 1))
      have hge3 := (Counts.constant u 3).le hrem.length
      have b0 := hrem.bit (Counts.constant u 0)
      have b1 := hrem.bit (Counts.constant u 1)
      have b2 := hrem.bit (Counts.constant u 2)
      have hrest := hrem.drop (Counts.constant u 3)
      have hu := hrest.readUnary_ok
      have hval := hrest.readUnary_val
      have htail := hrest.readUnary_rest
      have onLit := (Tests.fixed u true).cons ((hdone.unary.append hp1.unary).append hrest)
      have onInp := Writes.branch (hu.and (hval.lt hmaxW))
        ((Tests.fixed u true).cons ((hdone.unary.append hp1.unary).append htail)) failW
      have onNeg := (Tests.fixed u true).cons ((hdone.unary.append (hp1.add (Counts.constant u 1)).unary).append hrest)
      have onGrp := Writes.branch hu
        ((Tests.fixed u true).cons ((hdone.unary.append (hp1.add hval).unary).append htail)) failW
      have onTok := Writes.branch hge3
        (Writes.branch b0
          (Writes.branch b1 failW onGrp)
          (Writes.branch b1 (Writes.branch b2 onNeg onInp) onLit))
        failW
      have onOk := Writes.branch hp0 onPend0 onTok
      refine (Writes.branch hok onOk hold).eq fun z => ?_
      dsimp only [st]
      rw [Function.iterate_succ_apply']
      simp only [pOk_enc, pDone_enc, pPend_enc, pRem_enc]
      set ps := (parseStep (arity z.1) (count z.1))^[z.2.val] ⟨true, 0, 0, bs z.1⟩
      have hmk : ∀ (ok : Bool) (d p : Nat) (rem : List Bool),
          ps = ⟨ok, d, p, rem⟩ →
          (if ok = true then
            if decide (p = 0) = true then
              if decide (d < count z.1) = true then encodeParseState ⟨true, d + 1, 1, rem⟩
              else encodeParseState ⟨ok, d, p, rem⟩
            else
              if decide (3 ≤ rem.length) = true then
                if rem[0]?.getD false = true then
                  if rem[1]?.getD false = true then encodeParseState ⟨false, 0, 0, []⟩
                  else if (readUnary (rem.drop 3)).isSome = true then
                    true :: (unary d ++ unary (p - 1 + ((readUnary (rem.drop 3)).map Prod.fst).getD 0) ++
                      ((readUnary (rem.drop 3)).map Prod.snd).getD [])
                  else encodeParseState ⟨false, 0, 0, []⟩
                else if rem[1]?.getD false = true then
                  if rem[2]?.getD false = true then
                    true :: (unary d ++ unary (p - 1 + 1) ++ rem.drop 3)
                  else if ((readUnary (rem.drop 3)).isSome &&
                      decide (((readUnary (rem.drop 3)).map Prod.fst).getD 0 < arity z.1 + (d - 1))) = true then
                    true :: (unary d ++ unary (p - 1) ++ ((readUnary (rem.drop 3)).map Prod.snd).getD [])
                  else encodeParseState ⟨false, 0, 0, []⟩
                else true :: (unary d ++ unary (p - 1) ++ rem.drop 3)
              else encodeParseState ⟨false, 0, 0, []⟩
          else encodeParseState ⟨ok, d, p, rem⟩) = encodeParseState (parseStep (arity z.1) (count z.1) ⟨ok, d, p, rem⟩) := by
        rintro ok d p rem -
        cases ok with
        | false => rfl
        | true =>
          cases p with
          | zero =>
            by_cases hd : d < count z.1 <;> simp [parseStep, encodeParseState, hd]
          | succ p =>
            simp only [parseStep, Bool.not_true, Bool.false_eq_true, ite_false,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Nat.add_sub_cancel]
            rcases rem with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, rest⟩⟩⟩
            · rfl
            · rfl
            · rfl
            · simp [encodeParseState, List.append_assoc]
            · rfl
            · cases c with
              | false =>
                simp only [List.length_cons, show 3 ≤ rest.length + 3 by omega, decide_true, ite_true,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                  Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero]
                cases readUnary rest with
                | none => simp [encodeParseState]
                | some v =>
                  by_cases hv : v.1 < arity z.1 + (d - 1) <;>
                    simp [encodeParseState, hv, List.append_assoc]
              | true => simp [encodeParseState, List.append_assoc]
            · rfl
            · rfl
            · simp only [List.length_cons, show 3 ≤ rest.length + 3 by omega, decide_true, ite_true,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero]
              cases readUnary rest <;> simp [encodeParseState, List.append_assoc]
            · rfl
            · rfl
      exact hmk ps.ok ps.done ps.pending ps.rem rfl
    · exact encodeParseState_iter_le (arity a) (count a) (bs a) i
  let decOk := hrun.head
  let decBody := hrun.tail
  have hsplit : Writes s (fun a =>
      let ps := (parseStep (arity a) (count a))^[ (bs a).length ] ⟨true, 0, 0, bs a⟩
      unary ps.done ++ (unary ps.pending ++ ps.rem)) :=
    decBody.eq fun a => by simp [st, encodeParseState, List.append_assoc]
  obtain ⟨hd, hr⟩ := Writes.splitUnary hsplit
  obtain ⟨hp, hrem⟩ := Writes.splitUnary hr
  exact ⟨decOk.same fun _ => rfl, hd, hp, hrem⟩

/-- Parse a single `ActualRankEncoding.readCircuit` from a bit stream, emitting:
validity flag, gate count, output wire, exact encoded circuit, exact gate stream, and suffix. -/
theorem Writes.parseCircuit_parts {arity : A → Nat} {bits : A → List Bool}
    (har : Counts s arity) (hb : Writes s bits) :
    Tests s (fun a => (readCircuit (arity a) (bits a)).isSome) ∧
    Counts s (fun a => ((readCircuit (arity a) (bits a)).map fun p => p.1.gateCount).getD 0) ∧
    Counts s (fun a => ((readCircuit (arity a) (bits a)).map fun p => p.1.output.val).getD 0) ∧
    Writes s (fun a => ((readCircuit (arity a) (bits a)).map fun p => encodeCircuit p.1).getD []) ∧
    Writes s (fun a => ((readCircuit (arity a) (bits a)).map fun p =>
      encodeFields (fun i => encodeFormula (p.1.gate i))).getD []) ∧
    Writes s (fun a => ((readCircuit (arity a) (bits a)).map Prod.snd).getD []) := by
  have hu1 := hb.readUnary_ok
  have hg := hb.readUnary_val
  have hr1 := hb.readUnary_rest
  have hu2 := hr1.readUnary_ok
  have hw := hr1.readUnary_val
  have hr2 := hr1.readUnary_rest
  obtain ⟨pok, pdone, ppend, prem⟩ := Writes.parseStep_iter har hg hr2
  have hok_raw := ((((hu1.and hu2).and (hw.lt (har.add hg))).and pok).and (pdone.equal hg)).and
    (ppend.equal (Counts.constant s 0))
  have hok : Tests s (fun a => (readCircuit (arity a) (bits a)).isSome) := by
    refine hok_raw.same fun a => ?_
    rcases Option.eq_none_or_eq_some (readUnary (bits a)) with h1 | ⟨p1, h1⟩
    · rw [h1]; simp [readCircuit, h1]
    · simp only [h1, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
      rcases Option.eq_none_or_eq_some (readUnary p1.2) with h2 | ⟨p2, h2⟩
      · rw [h2]; simp [readCircuit, h1, h2]
      · simp only [h2, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
        have hba : bits a = unary p1.1 ++ unary p2.1 ++ p2.2 := by
          rw [readUnary_eq_append h1, readUnary_eq_append h2, List.append_assoc]
        rw [hba, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists, Prod.exists]
        obtain ⟨ok, d, p, rem, hps⟩ : ∃ ok d p rem,
            (parseStep (arity a) p1.1)^[p2.2.length] ⟨true, 0, 0, p2.2⟩ = ⟨ok, d, p, rem⟩ :=
          ⟨_, _, _, _, rfl⟩
        rw [hps]
        constructor
        · rintro ⟨⟨⟨hwi, rfl⟩, rfl⟩, rfl⟩
          obtain ⟨C, hC⟩ := (readCircuit_parse_iff (arity a) p1.1 p2.1 p2.2 rem).mpr ⟨hwi, hps⟩
          exact ⟨C, rem, hC⟩
        · rintro ⟨C, suf, hC⟩
          obtain ⟨hwi, hp'⟩ := (readCircuit_parse_iff (arity a) p1.1 p2.1 p2.2 suf).mp ⟨C, hC⟩
          rw [hps, ParseState.mk.injEq] at hp'
          exact ⟨⟨⟨hwi, hp'.1⟩, hp'.2.1⟩, hp'.2.2.1⟩
  have hbody := Writes.branch hok (hr2.take (hr2.length.sub prem.length)) (Writes.fixed s [])
  have hcirc := Writes.branch hok ((hg.unary.append hw.unary).append hbody) (Writes.fixed s [])
  have hsuf := Writes.branch hok prem (Writes.fixed s [])
  have hgv := Counts.ite hok hg (Counts.constant s 0)
  have hwv := Counts.ite hok hw (Counts.constant s 0)
  have hmatch : ∀ a (C : BooleanCircuit (arity a)) (suf : List Bool),
      readCircuit (arity a) (bits a) = some (C, suf) →
      readUnary (bits a) = some (C.gateCount, unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i)) ++ suf) ∧
      (parseStep (arity a) C.gateCount)^[(encodeFields (fun i => encodeFormula (C.gate i)) ++ suf).length]
        ⟨true, 0, 0, encodeFields (fun i => encodeFormula (C.gate i)) ++ suf⟩ = ⟨true, C.gateCount, 0, suf⟩ := by
    intro a C suf hrc
    have heq := readCircuit_eq_append hrc
    have h1 : readUnary (bits a) = some (C.gateCount, unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i)) ++ suf) := by
      rw [heq]; simp [encodeCircuit, List.append_assoc]
    have hrc' : readCircuit (arity a) (unary C.gateCount ++ unary C.output.val ++
        (encodeFields (fun i => encodeFormula (C.gate i)) ++ suf)) = some (C, suf) := by
      rw [heq] at hrc; simpa [encodeCircuit, List.append_assoc] using hrc
    exact ⟨h1, ((readCircuit_parse_iff _ _ _ _ _).mp ⟨C, hrc'⟩).2⟩
  refine ⟨hok, ?_, ?_, ?_, ?_, ?_⟩
  · refine hgv.same fun a => ?_
    cases hrc : readCircuit (arity a) (bits a) with
    | none => simp
    | some p => obtain ⟨h1, _⟩ := hmatch a p.1 p.2 hrc; simp [h1]
  · refine hwv.same fun a => ?_
    cases hrc : readCircuit (arity a) (bits a) with
    | none => simp
    | some p => obtain ⟨h1, _⟩ := hmatch a p.1 p.2 hrc; simp [h1, List.append_assoc]
  · refine hcirc.eq fun a => ?_
    cases hrc : readCircuit (arity a) (bits a) with
    | none => simp
    | some p =>
      obtain ⟨h1, hp⟩ := hmatch a p.1 p.2 hrc
      rw [h1]
      simp only [Option.isSome_some, Option.map_some, Option.getD_some, ite_true,
        List.append_assoc, readUnary_encode]
      rw [show encodeFields (fun i => encodeFormula (p.1.gate i)) ++ p.2 =
          encodeFields (fun i => encodeFormula (p.1.gate i)) ++ p.2 from rfl]
      rw [show (parseStep (arity a) p.1.gateCount)^[(encodeFields (fun i => encodeFormula (p.1.gate i)) ++ p.2).length]
          ⟨true, 0, 0, encodeFields (fun i => encodeFormula (p.1.gate i)) ++ p.2⟩ = ⟨true, p.1.gateCount, 0, p.2⟩ from hp]
      simp [encodeCircuit, List.append_assoc]
  · refine hbody.eq fun a => ?_
    cases hrc : readCircuit (arity a) (bits a) with
    | none => simp
    | some p =>
      obtain ⟨h1, hp⟩ := hmatch a p.1 p.2 hrc
      rw [h1]
      simp only [Option.isSome_some, Option.map_some, Option.getD_some, ite_true,
        List.append_assoc, readUnary_encode, hp]
      simp
  · refine hsuf.eq fun a => ?_
    cases hrc : readCircuit (arity a) (bits a) with
    | none => simp
    | some p =>
      obtain ⟨h1, hp⟩ := hmatch a p.1 p.2 hrc
      rw [h1]
      simp only [Option.isSome_some, Option.map_some, Option.getD_some, ite_true,
        List.append_assoc, readUnary_encode, hp]

/-! ### Parsing `k` consecutive circuits of arities `0, 1, ..., k - 1` -/

private def readLocalCircuitsAux (bits : List Bool) : Nat → Option (List (List Bool) × List Bool)
  | 0 => some ([], bits)
  | i + 1 => do
    let (acc, mid) ← readLocalCircuitsAux bits i
    let (C, suf) ← readCircuit i mid
    some (acc ++ [encodeCircuit C], suf)

private theorem readFields_congr {m : Nat} {f g : Fin m → Nat} (hfg : ∀ i, f i = g i) (bs : List Bool) :
    (readFields (fun i => readCircuit (f i)) bs).isSome = (readFields (fun i => readCircuit (g i)) bs).isSome ∧
    ∀ cs suf, readFields (fun i => readCircuit (f i)) bs = some (cs, suf) →
      ∃ cs', readFields (fun i => readCircuit (g i)) bs = some (cs', suf) ∧
        ∀ i, encodeCircuit (cs i) = encodeCircuit (cs' i) := by
  obtain rfl : f = g := funext hfg
  exact ⟨rfl, fun cs suf h => ⟨cs, h, fun _ => rfl⟩⟩

private theorem readLocalCircuitsAux_spec (bits : List Bool) (k : Nat) :
    (readFields (fun i : Fin k => readCircuit i.val) bits).isSome = (readLocalCircuitsAux bits k).isSome ∧
    ∀ cs suf, readFields (fun i : Fin k => readCircuit i.val) bits = some (cs, suf) →
      readLocalCircuitsAux bits k = some (List.ofFn (fun i => encodeCircuit (cs i)), suf) := by
  suffices hgen : ∀ (m off : Nat) (acc : List (List Bool)) (mid : List Bool),
      readLocalCircuitsAux bits off = some (acc, mid) →
      (match readFields (fun i : Fin m => readCircuit (off + i.val)) mid with
        | none => readLocalCircuitsAux bits (off + m) = none
        | some (cs, suf) => readLocalCircuitsAux bits (off + m) =
            some (acc ++ List.ofFn (fun i => encodeCircuit (cs i)), suf)) by
    have h0 := hgen k 0 [] bits rfl
    simp only [Nat.zero_add, List.nil_append] at h0
    obtain ⟨hc1, hc2⟩ := readFields_congr (f := fun i : Fin k => i.val) (g := fun i : Fin k => 0 + i.val)
      (fun i => (Nat.zero_add _).symm) bits
    cases hrf : readFields (fun i : Fin k => readCircuit i.val) bits with
    | none =>
      rw [hrf] at hc1
      cases hrf2 : readFields (fun i : Fin k => readCircuit (0 + i.val)) bits with
      | none => rw [hrf2] at h0; simp [h0]
      | some _ => rw [hrf2] at hc1; cases hc1
    | some p =>
      rcases p with ⟨cs0, suf0⟩
      obtain ⟨cs', hcs', heq⟩ := hc2 cs0 suf0 hrf
      rw [hcs'] at h0
      have hfn : List.ofFn (fun i => encodeCircuit (cs' i)) = List.ofFn (fun i => encodeCircuit (cs0 i)) :=
        congrArg List.ofFn (funext fun i => (heq i).symm)
      refine ⟨by simp [h0], ?_⟩
      intro cs suf he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp [h0, hfn]
  intro m
  induction m with
  | zero =>
    intro off acc mid hpre
    simp [readFields, hpre]
  | succ m ih =>
    intro off acc mid hpre
    simp only [readFields, Fin.val_zero, Nat.add_zero]
    cases hc : readCircuit off mid with
    | none =>
      have h1 : readLocalCircuitsAux bits (off + 1) = none := by
        simp [readLocalCircuitsAux, hpre, hc]
      have hnone : ∀ t, readLocalCircuitsAux bits (off + 1 + t) = none := by
        intro t; induction t with
        | zero => exact h1
        | succ t iht =>
          rw [show off + 1 + (t + 1) = (off + 1 + t) + 1 by omega]
          simp [readLocalCircuitsAux, iht]
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hnone m
    | some p =>
      simp only [bind, Option.bind_some]
      have h1 : readLocalCircuitsAux bits (off + 1) = some (acc ++ [encodeCircuit p.1], p.2) := by
        simp [readLocalCircuitsAux, hpre, hc]
      have hrec := ih (off + 1) (acc ++ [encodeCircuit p.1]) p.2 h1
      obtain ⟨hc1, hc2⟩ := readFields_congr (f := fun i : Fin m => off + i.succ.val)
        (g := fun i : Fin m => off + 1 + i.val) (fun i => by dsimp; omega) p.2
      cases hrf : readFields (fun i : Fin m => readCircuit (off + i.succ.val)) p.2 with
      | none =>
        rw [hrf] at hc1
        cases hrf' : readFields (fun i : Fin m => readCircuit (off + 1 + i.val)) p.2 with
        | none =>
          rw [hrf'] at hrec
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec
        | some _ => rw [hrf'] at hc1; cases hc1
      | some q =>
        obtain ⟨cs', hcs', heq⟩ := hc2 q.1 q.2 hrf
        rw [hcs'] at hrec
        simp only [Option.bind_some, pure, List.ofFn_succ]
        rw [show off + (m + 1) = off + 1 + m by omega, hrec]
        congr 2
        rw [List.append_assoc, List.singleton_append]
        congr 2
        exact congrArg List.ofFn (funext fun i => (heq i).symm)

private theorem readLocalCircuitsAux_len (bits : List Bool) (i : Nat) {suf : List Bool}
    {ls : List (List Bool)} (h : readLocalCircuitsAux bits i = some (ls, suf)) :
    (BitEmit.table ls).length + 2 * suf.length ≤ 2 * bits.length + i := by
  induction i generalizing ls suf with
  | zero =>
    simp [readLocalCircuitsAux] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [BitEmit.table]
  | succ i ih =>
    simp only [readLocalCircuitsAux] at h
    cases hp : readLocalCircuitsAux bits i with
    | none => simp [hp] at h
    | some q =>
      simp only [hp, bind, Option.bind_some] at h
      cases hc : readCircuit i q.2 with
      | none => simp [hc] at h
      | some c =>
        simp only [hc, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := ih hp
        have h2 := Writes.readCircuit_eq_append hc
        have hq : q.2.length = (encodeCircuit c.1).length + c.2.length := by rw [h2, List.length_append]
        simp only [BitEmit.table, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.length_append, List.append_nil, frame, unary_length] at h1 ⊢
        omega

theorem Writes.readLocalCircuits_parts {k : A → Nat} {bits : A → List Bool}
    (hk : Counts s k) (hb : Writes s bits) :
    Tests s (fun a => (readFields (fun i : Fin (k a) => readCircuit i.val) (bits a)).isSome) ∧
    Writes s (fun a => ((readFields (fun i : Fin (k a) => readCircuit i.val) (bits a)).map fun p =>
      BitEmit.table (List.ofFn fun i => encodeCircuit (p.1 i))).getD []) ∧
    Writes s (fun a => ((readFields (fun i : Fin (k a) => readCircuit i.val) (bits a)).map Prod.snd).getD []) := by
  let st : A → Nat → List Bool := fun a i =>
    match readLocalCircuitsAux (bits a) i with
    | none => [false]
    | some (ls, suf) => true :: frame (BitEmit.table ls) suf
  have hstart : Writes s (fun a => st a 0) :=
    (Tests.fixed s true).cons ((Writes.fixed s []).pair hb)
  have hcap : Counts s (fun a => 4 * (bits a).length + 2 * k a + 3) :=
    (((Counts.constant s 4).mul hb.length).add ((Counts.constant s 2).mul hk)).add (Counts.constant s 3)
  have hrun : Writes s (fun a => st a (k a)) := by
    refine Writes.boundedSteps hk hcap st hstart (fun u _ hi hold => ?_) (fun a i hik => ?_)
    · have hok := hold.head
      obtain ⟨_, htab, hmid⟩ := hold.tail.readFrame_parts
      obtain ⟨cok, _, _, cenc, _, csuf⟩ := Writes.parseCircuit_parts hi hmid
      have hnext := (Tests.fixed u true).cons ((htab.append (cenc.pair (Writes.fixed u []))).pair csuf)
      refine (Writes.branch (hok.and cok) hnext (Writes.fixed u [false])).eq fun z => ?_
      dsimp only [st, readLocalCircuitsAux]
      rcases Option.eq_none_or_eq_some (readLocalCircuitsAux (bits z.1) z.2.val) with hp | ⟨q, hp⟩
      · simp [hp]
      · simp only [hp, List.headD_cons, List.tail_cons, readFrame_encode, Option.map_some,
          Option.getD_some, bind, Option.bind_some, Bool.true_and]
        rcases Option.eq_none_or_eq_some (readCircuit z.2.val q.2) with hc | ⟨c, hc⟩
        · simp [hc]
        · simp [hc, BitEmit.table, List.flatMap_append]
    · dsimp only [st]
      cases h : readLocalCircuitsAux (bits a) i with
      | none => simp
      | some q =>
        have hl := readLocalCircuitsAux_len (bits a) i h
        simp only [List.length_cons, frame, List.length_append, unary_length]
        omega
  have hok := hrun.head
  obtain ⟨_, htab, hsuf⟩ := hrun.tail.readFrame_parts
  refine ⟨hok.same fun a => ?_, htab.eq fun a => ?_, hsuf.eq fun a => ?_⟩
  · obtain ⟨h1, _⟩ := readLocalCircuitsAux_spec (bits a) (k a)
    rw [h1]; dsimp only [st]; cases readLocalCircuitsAux (bits a) (k a) <;> rfl
  · obtain ⟨h1, h2⟩ := readLocalCircuitsAux_spec (bits a) (k a)
    dsimp only [st]
    cases hrf : readFields (fun i : Fin (k a) => readCircuit i.val) (bits a) with
    | none =>
      rw [hrf] at h1
      cases ha : readLocalCircuitsAux (bits a) (k a) with
      | none => rfl
      | some _ => rw [ha] at h1; cases h1
    | some p =>
      rw [h2 p.1 p.2 hrf]
      simp
  · obtain ⟨h1, h2⟩ := readLocalCircuitsAux_spec (bits a) (k a)
    dsimp only [st]
    cases hrf : readFields (fun i : Fin (k a) => readCircuit i.val) (bits a) with
    | none =>
      rw [hrf] at h1
      cases ha : readLocalCircuitsAux (bits a) (k a) with
      | none => rfl
      | some _ => rw [ha] at h1; cases h1
    | some p =>
      rw [h2 p.1 p.2 hrf]
      simp

/-! ### Parsers for `GlobalRankEncoding`, `ActualRankEncoding`, `SuccinctGraph`, `SuccinctTwoProverGame` -/

theorem Writes.normalizeSign {n : A → Nat} {src : A → List Bool}
    (hn : Counts s n) (hsrc : Writes s src) :
    Writes s (fun a => encodeSign (readSign (n a) (src a))) := by
  have hr : Writes s (fun a =>
      (List.finRange (n a * n a)).flatMap fun slot =>
        let p := finProdFinEquiv.symm slot
        [if h : p.2.val < p.1.val then readSign (n a) (src a) p.1 ⟨p.2.val, h⟩ else false]) := by
    apply Writes.rows (hn.mul hn)
    have hslot := Counts.column s (fun a => n a * n a)
    have hnr := hn.row (fun a => n a * n a)
    have hsrcr := hsrc.row (fun a => n a * n a)
    refine ((hslot.mod hnr |>.lt (hslot.div hnr)).and (hsrcr.bit hslot)).same fun z => ?_
    have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / n z.1 := by simp [finProdFinEquiv, Fin.divNat]
    have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % n z.1 := by simp [finProdFinEquiv, Fin.modNat]
    have h3 : ∀ (h : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val),
        (finProdFinEquiv ((finProdFinEquiv.symm z.2).1,
          ⟨(finProdFinEquiv.symm z.2).2.val, h.trans (finProdFinEquiv.symm z.2).1.isLt⟩)).val = z.2.val := by
      intro h; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply z.2)
    rw [← h1, ← h2]
    by_cases hji : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val
    · simp only [hji, decide_true, Bool.true_and, dite_true, readSign, readTable,
        List.getD_eq_getElem?_getD, h3 hji]
    · simp only [hji, decide_false, Bool.false_and, dite_false]
  refine hr.eq fun a => ?_
  have hfm : ∀ {α β : Type} (l : List α) (f : α → β), l.flatMap (fun x => [f x]) = l.map f := by
    intro _ _ l f; induction l <;> simp_all
  rw [hfm, encodeSign, encodeTable, List.ofFn_eq_map]

theorem Writes.normalizeSigns {n : A → Nat} {src : A → List Bool}
    (hn : Counts s n) (hsrc : Writes s src) :
    Writes s (fun a => encodeSigns (readSigns (n a) (src a))) :=
  (Writes.normalizeSign hn hsrc).append (Writes.normalizeSign hn (hsrc.drop (hn.mul hn)))

private theorem encodeSign_get {n : Nat} (f : (i : Fin n) → Fin i.val → Bool)
    (i : Fin n) (j : Fin i.val) :
    (encodeSign f)[i.val * n + j.val]?.getD false = f i j := by
  have hslot : i.val * n + j.val < n * n := by have := i.isLt; have := j.isLt; nlinarith
  have hsymm : finProdFinEquiv.symm ⟨i.val * n + j.val, hslot⟩ = (i, ⟨j.val, j.isLt.trans i.isLt⟩) := by
    apply finProdFinEquiv.injective; rw [finProdFinEquiv.apply_symm_apply]; ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [encodeSign, encodeTable, List.getElem?_ofFn, hslot, dite_true, Option.getD_some]
  generalize finProdFinEquiv.symm ⟨i.val * n + j.val, hslot⟩ = q at hsymm ⊢
  subst hsymm
  simp only [j.isLt, dite_true]

theorem Tests.signPos {n : A → Nat} {G : ∀ a, CertificateVerifier.Signs (n a)}
    {i : ∀ a, Fin (n a)} {j : ∀ a, Fin (i a).val}
    (hn : Counts s n) (hG : Writes s (fun a => encodeSigns (G a)))
    (hi : Counts s (fun a => (i a).val)) (hj : Counts s (fun a => (j a).val)) :
    Tests s (fun a => (G a).positive (i a) (j a)) := by
  refine (hG.bit ((hi.mul hn).add hj)).same fun a => ?_
  have hslot : (i a).val * n a + (j a).val < n a * n a := by
    have := (i a).isLt; have := (j a).isLt; nlinarith
  have hlen : (encodeSign (G a).positive).length = n a * n a := by simp [encodeSign, encodeTable]
  rw [encodeSigns, List.getElem?_append_left (hlen.symm ▸ hslot)]
  exact encodeSign_get (G a).positive (i a) (j a)

theorem Tests.signNeg {n : A → Nat} {G : ∀ a, CertificateVerifier.Signs (n a)}
    {i : ∀ a, Fin (n a)} {j : ∀ a, Fin (i a).val}
    (hn : Counts s n) (hG : Writes s (fun a => encodeSigns (G a)))
    (hi : Counts s (fun a => (i a).val)) (hj : Counts s (fun a => (j a).val)) :
    Tests s (fun a => (G a).negative (i a) (j a)) := by
  have h2 : Writes s (fun a => encodeSign (G a).negative) := by
    refine (hG.drop (hn.mul hn)).eq fun a => ?_
    simp [encodeSigns, encodeSign, encodeTable]
  exact (h2.bit ((hi.mul hn).add hj)).same fun a => encodeSign_get (G a).negative (i a) (j a)

theorem Writes.readGlobalInstance_parts {bits : A → List Bool} (hb : Writes s bits) :
    Tests s (fun a => (GlobalRankEncoding.readInstance (bits a)).isSome) ∧
    Counts s (fun a => ((GlobalRankEncoding.readInstance (bits a)).map GlobalRankEncoding.Instance.queries).getD 0) ∧
    Writes s (fun a => ((GlobalRankEncoding.readInstance (bits a)).map fun I => encodeSigns I.signs).getD []) ∧
    Writes s (fun a => ((GlobalRankEncoding.readInstance (bits a)).map fun I => encodeCircuit I.outputCircuit).getD []) ∧
    Writes s (fun a => ((GlobalRankEncoding.readInstance (bits a)).map fun I => encodeNat I.threshold).getD []) := by
  have hu := hb.readUnary_ok
  have hq := hb.readUnary_val
  have hrest := hb.readUnary_rest
  have hsz := (Counts.constant s 2).mul (hq.mul hq)
  have hokH := hu.and (hsz.le hrest.length)
  have hsignsRaw := Writes.normalizeSigns hq (hrest.take hsz)
  have hcircs := hrest.drop hsz
  obtain ⟨cok, _, _, cenc, _, cthr⟩ := Writes.parseCircuit_parts hq hcircs
  have hok := hokH.and cok
  have hstep : ∀ a, (GlobalRankEncoding.readInstance (bits a)) =
      match readUnary (bits a) with
      | none => none
      | some (n, rest) =>
        if 2 * (n * n) ≤ rest.length then
          match readCircuit n (rest.drop (2 * (n * n))) with
          | none => none
          | some (out, thr) => some ⟨n, readSigns n (rest.take (2 * (n * n))), out, readNat thr⟩
        else none := by
    intro a; unfold GlobalRankEncoding.readInstance RankHeaderTM.readHeader
    cases readUnary (bits a) with
    | none => rfl
    | some p =>
      dsimp only
      by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length
      · simp only [hl, ite_true, bind, Option.bind_some, pure]
        cases readCircuit p.1 (p.2.drop (2 * (p.1 * p.1))) <;> rfl
      · simp [hl]
  refine ⟨hok.same fun a => ?_, (Counts.ite hok hq (Counts.constant s 0)).same fun a => ?_,
    (Writes.branch hok hsignsRaw (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok cenc (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok cthr.stripLeadingFalse (Writes.fixed s [])).eq fun a => ?_⟩
  · rw [hstep a]; cases h1 : readUnary (bits a) with
    | none => simp
    | some p => by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length <;> simp [hl]; cases readCircuit p.1 _ <;> rfl
  · rw [hstep a]; cases h1 : readUnary (bits a) with
    | none => simp
    | some p => by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length <;> simp [hl]; cases readCircuit p.1 _ <;> rfl
  · rw [hstep a]; cases h1 : readUnary (bits a) with
    | none => simp
    | some p => by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length <;> simp [hl]; cases readCircuit p.1 _ <;> rfl
  · rw [hstep a]; cases h1 : readUnary (bits a) with
    | none => simp
    | some p => by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length <;> simp [hl]; cases readCircuit p.1 _ <;> rfl
  · rw [hstep a]; cases h1 : readUnary (bits a) with
    | none => simp
    | some p =>
      by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length
      · simp only [hl, ite_true, Option.isSome_some, Option.map_some, Option.getD_some,
          decide_true, Bool.true_and]
        cases readCircuit p.1 (p.2.drop (2 * (p.1 * p.1))) with
        | none => simp
        | some q => simp [stripLeadingFalse_readNat]
      · simp [hl]

theorem Writes.readActualInstance_parts {bits : A → List Bool} (hb : Writes s bits) :
    Tests s (fun a => (ActualRankEncoding.readInstance (bits a)).isSome) ∧
    Counts s (fun a => ((ActualRankEncoding.readInstance (bits a)).map ActualRankEncoding.Instance.queries).getD 0) ∧
    Writes s (fun a => ((ActualRankEncoding.readInstance (bits a)).map fun I => encodeSigns I.signs).getD []) ∧
    Writes s (fun a => ((ActualRankEncoding.readInstance (bits a)).map fun I =>
      BitEmit.table (List.ofFn fun i => encodeCircuit (I.localCircuit i))).getD []) ∧
    Writes s (fun a => ((ActualRankEncoding.readInstance (bits a)).map fun I => encodeCircuit I.outputCircuit).getD []) ∧
    Writes s (fun a => ((ActualRankEncoding.readInstance (bits a)).map fun I => encodeNat I.threshold).getD []) := by
  have hu := hb.readUnary_ok
  have hq := hb.readUnary_val
  have hrest := hb.readUnary_rest
  have hsz := (Counts.constant s 2).mul (hq.mul hq)
  have hokH := hu.and (hsz.le hrest.length)
  have hsignsRaw := Writes.normalizeSigns hq hrest
  obtain ⟨lok, ltab, lsuf⟩ := Writes.readLocalCircuits_parts hq (hrest.drop hsz)
  obtain ⟨cok, _, _, cenc, _, cthr⟩ := Writes.parseCircuit_parts hq lsuf
  have hok := (hokH.and lok).and cok
  have hstep : ∀ a, ActualRankEncoding.readInstance (bits a) =
      match readUnary (bits a) with
      | none => none
      | some (n, rest) =>
        if 2 * (n * n) ≤ rest.length then
          match readFields (fun i : Fin n => readCircuit i.val) (rest.drop (2 * (n * n))) with
          | none => none
          | some (cs, after) =>
            match readCircuit n after with
            | none => none
            | some (out, thr) => some ⟨n, readSigns n rest, cs, out, readNat thr⟩
        else none := by
    intro a; unfold ActualRankEncoding.readInstance
    cases readUnary (bits a) with
    | none => rfl
    | some p =>
      dsimp only; by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length
      · simp only [hl, ite_true, bind, Option.bind_some, pure]
        cases readFields (fun i : Fin p.1 => readCircuit i.val) (p.2.drop (2 * (p.1 * p.1))) with
        | none => rfl
        | some q => simp only [Option.bind_some]; cases readCircuit p.1 q.2 <;> rfl
      · simp [hl]
  refine ⟨hok.same fun a => ?_, (Counts.ite hok hq (Counts.constant s 0)).same fun a => ?_,
    (Writes.branch hok hsignsRaw (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok ltab (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok cenc (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok cthr.stripLeadingFalse (Writes.fixed s [])).eq fun a => ?_⟩
  all_goals
    rw [hstep a]
    cases readUnary (bits a) with
    | none => simp
    | some p =>
      by_cases hl : 2 * (p.1 * p.1) ≤ p.2.length
      · simp only [hl, ite_true, Option.isSome_some, Option.map_some, Option.getD_some,
          decide_true, Bool.true_and]
        cases readFields (fun i : Fin p.1 => readCircuit i.val) (p.2.drop (2 * (p.1 * p.1))) with
        | none => simp
        | some q =>
          simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
          cases readCircuit p.1 q.2 with
          | none => simp
          | some c => simp [stripLeadingFalse_readNat]
      · simp [hl]

private theorem readCircuit_congr_ar {m n : Nat} (h : m = n) (bits : List Bool) :
    (readCircuit m bits).isSome = (readCircuit n bits).isSome ∧
    ((readCircuit m bits).map fun p => encodeCircuit p.1).getD [] =
      ((readCircuit n bits).map fun p => encodeCircuit p.1).getD [] ∧
    ((readCircuit m bits).map Prod.snd).getD [] = ((readCircuit n bits).map Prod.snd).getD [] := by
  subst h; exact ⟨rfl, rfl, rfl⟩

theorem Writes.readGraph_parts {bits : A → List Bool} (hb : Writes s bits) :
    Tests s (fun a => (readGraph (bits a)).isSome) ∧
    Counts s (fun a => ((readGraph (bits a)).map SuccinctGraph.addrBits).getD 0) ∧
    Writes s (fun a => ((readGraph (bits a)).map fun G => encodeCircuit G.valid).getD []) ∧
    Writes s (fun a => ((readGraph (bits a)).map fun G => encodeCircuit G.edge).getD []) := by
  have hu := hb.readUnary_ok
  have hbi := hb.readUnary_val
  have hrest := hb.readUnary_rest
  obtain ⟨fok, hvBits, heBits⟩ := hrest.readFrame_parts
  obtain ⟨vok, _, _, venc, _, vsuf⟩ := Writes.parseCircuit_parts hbi hvBits
  obtain ⟨eok, _, _, eenc, _, esuf⟩ := Writes.parseCircuit_parts ((Counts.constant s 2).mul hbi) heBits
  have hok := ((((hu.and fok).and vok).and eok).and (vsuf.length.equal (Counts.constant s 0))).and
    (esuf.length.equal (Counts.constant s 0))
  refine ⟨hok.same fun a => ?_, (Counts.ite hok hbi (Counts.constant s 0)).same fun a => ?_,
    (Writes.branch hok venc (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok eenc (Writes.fixed s [])).eq fun a => ?_⟩
  all_goals
    unfold readGraph
    rcases Option.eq_none_or_eq_some (readUnary (bits a)) with h1 | ⟨p, h1⟩
    · simp [h1]
    · have hp1 : ((readUnary (bits a)).map Prod.fst).getD 0 = p.1 := by simp [h1]
      have hp2 : ((readUnary (bits a)).map Prod.snd).getD [] = p.2 := by simp [h1]
      simp only [h1, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, bind, Option.bind_some]
      rcases Option.eq_none_or_eq_some (readFrame p.2) with h2 | ⟨f, h2⟩
      · simp [h2]
      · simp only [h2, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
        obtain ⟨cv1, cv2, cv3⟩ := readCircuit_congr_ar hp1 f.1
        obtain ⟨ce1, ce2, ce3⟩ := readCircuit_congr_ar (congrArg (2 * ·) hp1) f.2
        simp only [cv1, cv2, cv3, ce1, ce2, ce3]
        rcases Option.eq_none_or_eq_some (readCircuit p.1 f.1) with h3 | ⟨⟨vc, vt⟩, h3⟩
        · simp [h3]
        · simp only [h3, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
          rcases Option.eq_none_or_eq_some (readCircuit (2 * p.1) f.2) with h4 | ⟨⟨ec, et⟩, h4⟩
          · simp [h4]
          · simp only [h4, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
            cases vt <;> cases et <;> simp

theorem Writes.readTotalGraph_parts {bits : A → List Bool} (hb : Writes s bits) :
    Tests s (fun a => (readTotalGraph (bits a)).isSome) ∧
    Counts s (fun a => ((readTotalGraph (bits a)).map TotalSuccinctGraph.addrBits).getD 0) ∧
    Writes s (fun a => ((readTotalGraph (bits a)).map fun G => encodeCircuit G.edge).getD []) := by
  have hu := hb.readUnary_ok
  have hbi := hb.readUnary_val
  have hrest := hb.readUnary_rest
  obtain ⟨eok, _, _, eenc, _, esuf⟩ := Writes.parseCircuit_parts ((Counts.constant s 2).mul hbi) hrest
  have hok := (hu.and eok).and (esuf.length.equal (Counts.constant s 0))
  refine ⟨hok.same fun a => ?_, (Counts.ite hok hbi (Counts.constant s 0)).same fun a => ?_,
    (Writes.branch hok eenc (Writes.fixed s [])).eq fun a => ?_⟩
  all_goals
    unfold readTotalGraph
    rcases Option.eq_none_or_eq_some (readUnary (bits a)) with h1 | ⟨p, h1⟩
    · simp [h1]
    · have hp1 : ((readUnary (bits a)).map Prod.fst).getD 0 = p.1 := by simp [h1]
      obtain ⟨ce1, ce2, ce3⟩ := readCircuit_congr_ar (congrArg (2 * ·) hp1) p.2
      simp only [h1, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, bind, Option.bind_some,
        ce1, ce2, ce3]
      rcases Option.eq_none_or_eq_some (readCircuit (2 * p.1) p.2) with h2 | ⟨⟨ec, et⟩, h2⟩
      · simp [h2]
      · simp only [h2, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
        cases et <;> simp

theorem decodeCircuitList_length (n : Nat) : ∀ {xs : List (List Bool)} {cs : List (BooleanCircuit n)},
    decodeCircuitList n xs = some cs → cs.length = xs.length
  | [], _, h => by simp [decodeCircuitList] at h; subst h; rfl
  | x :: xs, _, h => by
    simp only [decodeCircuitList] at h
    cases hx : decodeExactCircuit n x with
    | none => simp [hx] at h
    | some C =>
      simp only [hx, bind, Option.bind_some] at h
      cases hxs : decodeCircuitList n xs with
      | none => simp [hxs] at h
      | some cs =>
        simp only [hxs, Option.bind_some, Option.some.injEq] at h
        subst h; simp [decodeCircuitList_length n hxs]

theorem decodeCircuitList_isSome_iff (n : Nat) (xs : List (List Bool)) :
    (decodeCircuitList n xs).isSome = true ↔ ∀ i : Fin xs.length, (decodeExactCircuit n xs[i.val]).isSome = true := by
  induction xs with
  | nil => simp [decodeCircuitList]
  | cons x xs ih =>
    simp only [decodeCircuitList]
    cases hx : decodeExactCircuit n x with
    | none =>
      simp only [bind, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨⟨0, Nat.succ_pos _⟩, by simp [hx]⟩
    | some C =>
      simp only [bind, Option.bind_some]
      cases hxs : decodeCircuitList n xs with
      | none =>
        simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
        have hnot : ¬ ∀ i : Fin xs.length, (decodeExactCircuit n xs[i.val]).isSome = true := by
          rw [← ih, hxs]; simp
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        exact ⟨i.succ, by simpa using hi⟩
      | some cs =>
        simp only [Option.bind_some, Option.isSome_some, true_iff]
        have hall := ih.mp (by rw [hxs]; rfl)
        intro i
        cases i using Fin.cases with
        | zero => simp [hx]
        | succ j => simpa using hall j

theorem decodeCircuitList_encode (n : Nat) : ∀ {xs : List (List Bool)} {cs : List (BooleanCircuit n)},
    decodeCircuitList n xs = some cs → xs = cs.map encodeCircuit
  | [], _, h => by simp [decodeCircuitList] at h; subst h; rfl
  | x :: xs, _, h => by
    simp only [decodeCircuitList] at h
    cases hx : decodeExactCircuit n x with
    | none => simp [hx] at h
    | some C =>
      simp only [hx, bind, Option.bind_some] at h
      cases hxs : decodeCircuitList n xs with
      | none => simp [hxs] at h
      | some cs =>
        simp only [hxs, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, decodeCircuitList_encode n hxs, List.cons.injEq, and_true]
        unfold decodeExactCircuit at hx
        cases hr : readCircuit n x with
        | none => simp [hr] at hx
        | some p =>
          simp only [hr, bind, Option.bind_some] at hx
          cases ht : p.2 with
          | nil =>
            simp only [ht, List.isEmpty_nil, ite_true, Option.some.injEq] at hx
            subst hx; simpa [ht] using Writes.readCircuit_eq_append hr
          | cons _ _ => simp [ht] at hx

private theorem readExactList_parts {k r : A → Nat} {bits : A → List Bool}
    (hk : Counts s k) (hr : Counts s r) (hb : Writes s bits) :
    Tests s (fun a => match readFrameList (k a) (bits a) with
      | none => false
      | some (xs, _) => (decodeCircuitList (r a) xs).isSome) ∧
    Writes s (fun a => match readFrameList (k a) (bits a) with
      | none => []
      | some (xs, _) =>
        match decodeCircuitList (r a) xs with
        | none => []
        | some cs => BitEmit.table (cs.map encodeCircuit)) ∧
    Writes s (fun a => ((readFrameList (k a) (bits a)).map Prod.snd).getD []) := by
  obtain ⟨flOk, flTab, flSuf⟩ := Writes.readFrameList_parts hk hb
  let rows := fun a => ((readFrameList (k a) (bits a)).map Prod.fst).getD []
  let lenR := fun a => (rows a).length
  have hlenR : Counts s lenR := (Counts.ite flOk hk (Counts.constant s 0)).same fun a => by
    dsimp [lenR, rows]
    cases h : readFrameList (k a) (bits a) with
    | none => simp
    | some p => simp [readFrameList_length h]
  have htabEq : Writes s (fun a => BitEmit.table (rows a)) := flTab.eq fun a => by
    dsimp [rows]; cases readFrameList (k a) (bits a) <;> rfl
  have hall : Tests s (fun a => decide (∀ i : Fin (lenR a), (decodeExactCircuit (r a) (rows a)[i.val]).isSome = true)) := by
    apply Tests.every hlenR
    have hentry := (htabEq.row lenR).lookupFrame (Counts.column s lenR) (fun z => z.2.isLt)
    obtain ⟨cok, _, _, _, _, csuf⟩ := Writes.parseCircuit_parts (hr.row lenR) hentry
    refine (cok.and (csuf.length.equal (Counts.constant _ 0))).same fun z => ?_
    unfold decodeExactCircuit
    rcases Option.eq_none_or_eq_some (readCircuit (r z.1) (rows z.1)[z.2.val]) with h | ⟨⟨pc, pt⟩, h⟩
    · simp [h]
    · simp only [h, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, bind, Option.bind_some]
      cases pt <;> simp
  have hok : Tests s (fun a => match readFrameList (k a) (bits a) with
      | none => false
      | some (xs, _) => (decodeCircuitList (r a) xs).isSome) := by
    refine (flOk.and hall).same fun a => ?_
    rcases Option.eq_none_or_eq_some (readFrameList (k a) (bits a)) with h | ⟨⟨xs, suf⟩, h⟩
    · simp [h]
    · have hrows : rows a = xs := by simp [rows, h]
      rw [Bool.eq_iff_iff]
      simp only [h, Option.isSome_some, Bool.true_and, decide_eq_true_eq, decodeCircuitList_isSome_iff]
      constructor
      · intro hi i; simpa [hrows, lenR] using hi ⟨i.val, by simp [lenR, hrows]⟩
      · intro hi i; simpa [hrows, lenR] using hi ⟨i.val, by simpa [lenR, hrows] using i.isLt⟩
  have htab : Writes s (fun a => match readFrameList (k a) (bits a) with
      | none => []
      | some (xs, _) =>
        match decodeCircuitList (r a) xs with
        | none => []
        | some cs => BitEmit.table (cs.map encodeCircuit)) := by
    refine (Writes.branch hok flTab (Writes.fixed s [])).eq fun a => ?_
    rcases Option.eq_none_or_eq_some (readFrameList (k a) (bits a)) with h | ⟨⟨xs, suf⟩, h⟩
    · simp [h]
    · simp only [h]
      rcases Option.eq_none_or_eq_some (decodeCircuitList (r a) xs) with hd | ⟨cs, hd⟩
      · simp [hd]
      · rw [hd]
        simp only [Option.isSome_some, ite_true, Option.map_some, Option.getD_some]
        rw [decodeCircuitList_encode (r a) hd]
  exact ⟨hok, htab, flSuf⟩

theorem readFrameList_eq_append : ∀ {k : Nat} {bits suf : List Bool} {xs : List (List Bool)},
    readFrameList k bits = some (xs, suf) → bits = BitEmit.table xs ++ suf
  | 0, _, _, _, h => by simp [readFrameList] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | k + 1, bits, _, _, h => by
    simp only [readFrameList] at h
    rcases Option.eq_none_or_eq_some (readFrame bits) with hf | ⟨p, hf⟩
    · simp [hf] at h
    · simp only [hf, bind, Option.bind_some] at h
      rcases Option.eq_none_or_eq_some (readFrameList k p.2) with hr | ⟨q, hr⟩
      · simp [hr] at h
      · simp only [hr, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [readFrame_eq_some hf, readFrameList_eq_append hr, BitEmit.table_cons, frame,
          List.append_assoc]

private def readGameHead (bits : List Bool) : Option (Nat × Nat × Nat × Nat × Nat × List Bool) := do
  let (r, b1) ← readUnary bits
  let (q₁, b2) ← readUnary b1
  let (q₂, b3) ← readUnary b2
  let (a₁, b4) ← readUnary b3
  let (a₂, b5) ← readUnary b4
  some (r, q₁, q₂, a₁, a₂, b5)

private def uVal (w : List Bool) : Nat := ((readUnary w).map Prod.fst).getD 0
private def uRest (w : List Bool) : List Bool := ((readUnary w).map Prod.snd).getD []
private def uOk (w : List Bool) : Bool := (readUnary w).isSome

private theorem readGameHead_parts {bits : A → List Bool} (hb : Writes s bits) :
    Tests s (fun a => (readGameHead (bits a)).isSome) ∧
    Counts s (fun a => ((readGameHead (bits a)).map fun t => t.1).getD 0) ∧
    Counts s (fun a => ((readGameHead (bits a)).map fun t => t.2.1).getD 0) ∧
    Counts s (fun a => ((readGameHead (bits a)).map fun t => t.2.2.1).getD 0) ∧
    Counts s (fun a => ((readGameHead (bits a)).map fun t => t.2.2.2.1).getD 0) ∧
    Counts s (fun a => ((readGameHead (bits a)).map fun t => t.2.2.2.2.1).getD 0) ∧
    Writes s (fun a => ((readGameHead (bits a)).map fun t => t.2.2.2.2.2).getD []) := by
  have b1 : Writes s (fun a => uRest (bits a)) := hb.readUnary_rest
  have b2 : Writes s (fun a => uRest (uRest (bits a))) := b1.readUnary_rest
  have b3 : Writes s (fun a => uRest (uRest (uRest (bits a)))) := b2.readUnary_rest
  have b4 : Writes s (fun a => uRest (uRest (uRest (uRest (bits a))))) := b3.readUnary_rest
  have b5 : Writes s (fun a => uRest (uRest (uRest (uRest (uRest (bits a)))))) := b4.readUnary_rest
  have r1 : Counts s (fun a => uVal (bits a)) := hb.readUnary_val
  have r2 : Counts s (fun a => uVal (uRest (bits a))) := b1.readUnary_val
  have r3 : Counts s (fun a => uVal (uRest (uRest (bits a)))) := b2.readUnary_val
  have r4 : Counts s (fun a => uVal (uRest (uRest (uRest (bits a))))) := b3.readUnary_val
  have r5 : Counts s (fun a => uVal (uRest (uRest (uRest (uRest (bits a)))))) := b4.readUnary_val
  have u1 : Tests s (fun a => uOk (bits a)) := hb.readUnary_ok
  have u2 : Tests s (fun a => uOk (uRest (bits a))) := b1.readUnary_ok
  have u3 : Tests s (fun a => uOk (uRest (uRest (bits a)))) := b2.readUnary_ok
  have u4 : Tests s (fun a => uOk (uRest (uRest (uRest (bits a))))) := b3.readUnary_ok
  have u5 : Tests s (fun a => uOk (uRest (uRest (uRest (uRest (bits a)))))) := b4.readUnary_ok
  have hok := (((u1.and u2).and u3).and u4).and u5
  have hspec : ∀ w,
      ((((uOk w && uOk (uRest w)) && uOk (uRest (uRest w))) && uOk (uRest (uRest (uRest w)))) &&
          uOk (uRest (uRest (uRest (uRest w))))) = (readGameHead w).isSome ∧
      ∀ r q1 q2 a1 a2 rest, readGameHead w = some (r, q1, q2, a1, a2, rest) →
        uVal w = r ∧ uVal (uRest w) = q1 ∧ uVal (uRest (uRest w)) = q2 ∧
        uVal (uRest (uRest (uRest w))) = a1 ∧ uVal (uRest (uRest (uRest (uRest w)))) = a2 ∧
        uRest (uRest (uRest (uRest (uRest w)))) = rest := by
    intro w; unfold readGameHead
    rcases Option.eq_none_or_eq_some (readUnary w) with h1 | ⟨p1, h1⟩
    · simp [h1, uOk]
    · simp only [h1, uOk, uRest, uVal, Option.isSome_some, Option.map_some, Option.getD_some,
        Bool.true_and, bind, Option.bind_some]
      rcases Option.eq_none_or_eq_some (readUnary p1.2) with h2 | ⟨p2, h2⟩
      · simp [h2]
      · simp only [h2, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
        rcases Option.eq_none_or_eq_some (readUnary p2.2) with h3 | ⟨p3, h3⟩
        · simp [h3]
        · simp only [h3, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
          rcases Option.eq_none_or_eq_some (readUnary p3.2) with h4 | ⟨p4, h4⟩
          · simp [h4]
          · simp only [h4, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
            rcases Option.eq_none_or_eq_some (readUnary p4.2) with h5 | ⟨p5, h5⟩
            · simp [h5]
            · simp only [h5, Option.isSome_some, Option.map_some, Option.getD_some, Option.bind_some,
                Option.some.injEq, Prod.mk.injEq, true_and]
              rintro _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hok' : Tests s (fun a => (readGameHead (bits a)).isSome) := hok.same fun a => (hspec (bits a)).1
  refine ⟨hok',
    (Counts.ite hok' r1 (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok' r2 (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok' r3 (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok' r4 (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok' r5 (Counts.constant s 0)).same fun a => ?_,
    (Writes.branch hok' b5 (Writes.fixed s [])).eq fun a => ?_⟩
  all_goals
    cases hg : readGameHead (bits a) with
    | none => simp
    | some t =>
      rcases t with ⟨r, q1, q2, a1, a2, rest⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (hspec (bits a)).2 r q1 q2 a1 a2 rest hg
      simp [e1, e2, e3, e4, e5, e6]

private def exactListOk (k r : Nat) (w : List Bool) : Bool :=
  match readFrameList k w with
  | none => false
  | some (xs, _) => (decodeCircuitList r xs).isSome

private def exactListTab (k r : Nat) (w : List Bool) : List Bool :=
  match readFrameList k w with
  | none => []
  | some (xs, _) =>
    match decodeCircuitList r xs with
    | none => []
    | some cs => BitEmit.table (cs.map encodeCircuit)

private def exactListSuf (k : Nat) (w : List Bool) : List Bool :=
  ((readFrameList k w).map Prod.snd).getD []

private theorem exactList_parts {k r : A → Nat} {bits : A → List Bool}
    (hk : Counts s k) (hr : Counts s r) (hb : Writes s bits) :
    Tests s (fun a => exactListOk (k a) (r a) (bits a)) ∧
    Writes s (fun a => exactListTab (k a) (r a) (bits a)) ∧
    Writes s (fun a => exactListSuf (k a) (bits a)) :=
  ⟨(readExactList_parts hk hr hb).1.same fun _ => rfl,
    (readExactList_parts hk hr hb).2.1.eq fun a => by
      dsimp only [exactListTab]
      cases readFrameList (k a) (bits a) with
      | none => rfl
      | some p => rcases p with ⟨xs, _⟩; dsimp only; cases decodeCircuitList (r a) xs <;> rfl,
    (readExactList_parts hk hr hb).2.2.eq fun _ => rfl⟩

private def readGameBody (r q₁ q₂ a₁ a₂ : Nat) (b5 : List Bool) : Option SuccinctTwoProverGame := do
  let (q1Raw, b6) ← readFrameList q₁ b5
  let (q2Raw, b7) ← readFrameList q₂ b6
  let q1List ← decodeCircuitList r q1Raw
  let q2List ← decodeCircuitList r q2Raw
  let acc ← decodeExactCircuit (r + a₁ + a₂) b7
  if h1 : q1List.length = q₁ then
    if h2 : q2List.length = q₂ then
      some ⟨r, q₁, q₂, a₁, a₂,
        fun i => q1List[i.val]'(by omega),
        fun j => q2List[j.val]'(by omega), acc⟩
    else none
  else none

private theorem readGameBody_spec (r q₁ q₂ a₁ a₂ : Nat) (b5 : List Bool) :
    (exactListOk q₁ r b5 && exactListOk q₂ r (exactListSuf q₁ b5) &&
      (readCircuit (r + a₁ + a₂) (exactListSuf q₂ (exactListSuf q₁ b5))).isSome &&
      decide ((((readCircuit (r + a₁ + a₂) (exactListSuf q₂ (exactListSuf q₁ b5))).map Prod.snd).getD []).length = 0)) =
      (readGameBody r q₁ q₂ a₁ a₂ b5).isSome ∧
    ∀ Γ, readGameBody r q₁ q₂ a₁ a₂ b5 = some Γ →
      Γ.r = r ∧ Γ.q₁ = q₁ ∧ Γ.q₂ = q₂ ∧ Γ.a₁ = a₁ ∧ Γ.a₂ = a₂ ∧
      exactListTab q₁ r b5 = BitEmit.table (List.ofFn fun i => encodeCircuit (Γ.question₁ i)) ∧
      exactListTab q₂ r (exactListSuf q₁ b5) = BitEmit.table (List.ofFn fun j => encodeCircuit (Γ.question₂ j)) ∧
      ((readCircuit (r + a₁ + a₂) (exactListSuf q₂ (exactListSuf q₁ b5))).map fun p => encodeCircuit p.1).getD [] =
        encodeCircuit Γ.accept := by
  unfold readGameBody
  rcases Option.eq_none_or_eq_some (readFrameList q₁ b5) with h1 | ⟨f1, h1⟩
  · simp [h1, exactListOk]
  · simp only [h1, exactListOk, exactListSuf, exactListTab, Option.map_some, Option.getD_some,
      bind, Option.bind_some]
    rcases Option.eq_none_or_eq_some (readFrameList q₂ f1.2) with h2 | ⟨f2, h2⟩
    · simp [h2]
    · simp only [h2, Option.map_some, Option.getD_some, Option.bind_some]
      rcases Option.eq_none_or_eq_some (decodeCircuitList r f1.1) with d1 | ⟨cs1, d1⟩
      · simp [d1]
      · simp only [d1, Option.isSome_some, Bool.true_and, Option.bind_some]
        rcases Option.eq_none_or_eq_some (decodeCircuitList r f2.1) with d2 | ⟨cs2, d2⟩
        · simp [d2]
        · simp only [d2, Option.isSome_some, Bool.true_and, Option.bind_some]
          unfold decodeExactCircuit
          rcases Option.eq_none_or_eq_some (readCircuit (r + a₁ + a₂) f2.2) with ha | ⟨⟨acC, acT⟩, ha⟩
          · simp [ha]
          · simp only [ha, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
            have hl1 : cs1.length = q₁ := (decodeCircuitList_length _ d1).trans (readFrameList_length h1)
            have hl2 : cs2.length = q₂ := (decodeCircuitList_length _ d2).trans (readFrameList_length h2)
            cases acT with
            | nil =>
              simp only [List.length_nil, decide_true, bind, List.isEmpty_nil,
                ite_true, Option.bind_some, hl1, hl2, dite_true, Option.isSome_some, Option.some.injEq,
                true_and]
              intro Γ hΓ; subst hΓ
              refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
              · congr 1; apply List.ext_getElem <;> simp [hl1]
              · congr 1; apply List.ext_getElem <;> simp [hl2]
            | cons _ _ => simp

private theorem readGame_eq_head_body (w : List Bool) :
    readGame w = (readGameHead w).bind fun t =>
      readGameBody t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
  unfold readGame readGameHead readGameBody
  rcases Option.eq_none_or_eq_some (readUnary w) with h1 | ⟨p1, h1⟩
  · simp only [h1, bind, Option.bind_none]
  · simp only [h1, bind, Option.bind_some]
    rcases Option.eq_none_or_eq_some (readUnary p1.2) with h2 | ⟨p2, h2⟩
    · simp only [h2, Option.bind_none]
    · simp only [h2, Option.bind_some]
      rcases Option.eq_none_or_eq_some (readUnary p2.2) with h3 | ⟨p3, h3⟩
      · simp only [h3, Option.bind_none]
      · simp only [h3, Option.bind_some]
        rcases Option.eq_none_or_eq_some (readUnary p3.2) with h4 | ⟨p4, h4⟩
        · simp only [h4, Option.bind_none]
        · simp only [h4, Option.bind_some]
          rcases Option.eq_none_or_eq_some (readUnary p4.2) with h5 | ⟨p5, h5⟩
          · simp only [h5, Option.bind_none]
          · simp only [h5, Option.bind_some]

theorem Writes.readGame_parts {bits : A → List Bool} (hb : Writes s bits) :
    Tests s (fun a => (readGame (bits a)).isSome) ∧
    Counts s (fun a => ((readGame (bits a)).map SuccinctTwoProverGame.r).getD 0) ∧
    Counts s (fun a => ((readGame (bits a)).map SuccinctTwoProverGame.q₁).getD 0) ∧
    Counts s (fun a => ((readGame (bits a)).map SuccinctTwoProverGame.q₂).getD 0) ∧
    Counts s (fun a => ((readGame (bits a)).map SuccinctTwoProverGame.a₁).getD 0) ∧
    Counts s (fun a => ((readGame (bits a)).map SuccinctTwoProverGame.a₂).getD 0) ∧
    Writes s (fun a => ((readGame (bits a)).map fun Γ =>
      BitEmit.table (List.ofFn fun i => encodeCircuit (Γ.question₁ i))).getD []) ∧
    Writes s (fun a => ((readGame (bits a)).map fun Γ =>
      BitEmit.table (List.ofFn fun j => encodeCircuit (Γ.question₂ j))).getD []) ∧
    Writes s (fun a => ((readGame (bits a)).map fun Γ => encodeCircuit Γ.accept).getD []) := by
  obtain ⟨hokH, hr, hq1, hq2, ha1, ha2, hb5⟩ := readGameHead_parts hb
  obtain ⟨ok1, tab1, hb6⟩ := exactList_parts hq1 hr hb5
  obtain ⟨ok2, tab2, hb7⟩ := exactList_parts hq2 hr hb6
  obtain ⟨aok, _, _, aenc, _, asuf⟩ := Writes.parseCircuit_parts ((hr.add ha1).add ha2) hb7
  have hokRaw := hokH.and (((ok1.and ok2).and aok).and (asuf.length.equal (Counts.constant s 0)))
  have hok : Tests s (fun a => (readGame (bits a)).isSome) := by
    refine hokRaw.same fun a => ?_
    rw [readGame_eq_head_body (bits a)]
    rcases Option.eq_none_or_eq_some (readGameHead (bits a)) with hh | ⟨t, hh⟩
    · simp only [hh, Option.isSome_none, Bool.false_and, Option.bind_none]
    · rcases t with ⟨r, q1, q2, a1, a2, rest⟩
      have har : ((readGameHead (bits a)).map fun t => t.1).getD 0 +
          ((readGameHead (bits a)).map fun t => t.2.2.2.1).getD 0 +
          ((readGameHead (bits a)).map fun t => t.2.2.2.2.1).getD 0 = r + a1 + a2 := by simp [hh]
      simp only [hh, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, Option.bind_some]
      rw [(readCircuit_congr_ar har _).1, (readCircuit_congr_ar har _).2.2]
      exact (readGameBody_spec r q1 q2 a1 a2 rest).1
  refine ⟨hok,
    (Counts.ite hok hr (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok hq1 (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok hq2 (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok ha1 (Counts.constant s 0)).same fun a => ?_,
    (Counts.ite hok ha2 (Counts.constant s 0)).same fun a => ?_,
    (Writes.branch hok tab1 (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok tab2 (Writes.fixed s [])).eq fun a => ?_,
    (Writes.branch hok aenc (Writes.fixed s [])).eq fun a => ?_⟩
  all_goals
    rw [readGame_eq_head_body (bits a)]
    rcases Option.eq_none_or_eq_some (readGameHead (bits a)) with hh | ⟨t, hh⟩
    · simp only [hh, Option.bind_none, Option.isSome_none, Option.map_none, Option.getD_none,
        Bool.false_eq_true, ite_false]
    · rcases t with ⟨r, q1, q2, a1, a2, rest⟩
      simp only [hh, Option.map_some, Option.getD_some, Option.bind_some]
      rcases Option.eq_none_or_eq_some (readGameBody r q1 q2 a1 a2 rest) with hb' | ⟨Γ, hb'⟩
      · simp only [hb', Option.isSome_none, Option.map_none, Option.getD_none, Bool.false_eq_true, ite_false]
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := (readGameBody_spec r q1 q2 a1 a2 rest).2 Γ hb'
        have hae : ((readCircuit
            (((readGameHead (bits a)).map fun t => t.1).getD 0 +
              ((readGameHead (bits a)).map fun t => t.2.2.2.1).getD 0 +
              ((readGameHead (bits a)).map fun t => t.2.2.2.2.1).getD 0)
            (exactListSuf q2 (exactListSuf q1 rest))).map fun p => encodeCircuit p.1).getD [] =
            encodeCircuit Γ.accept := by
          have har : ((readGameHead (bits a)).map fun t => t.1).getD 0 +
              ((readGameHead (bits a)).map fun t => t.2.2.2.1).getD 0 +
              ((readGameHead (bits a)).map fun t => t.2.2.2.2.1).getD 0 = r + a1 + a2 := by simp [hh]
          rw [(readCircuit_congr_ar har (exactListSuf q2 (exactListSuf q1 rest))).2.1, e8]
        simp only [hb', Option.isSome_some, Option.map_some, Option.getD_some, ite_true,
          e1, e2, e3, e4, e5, e6, e7, hae]

end NPOracle.BitEmit
