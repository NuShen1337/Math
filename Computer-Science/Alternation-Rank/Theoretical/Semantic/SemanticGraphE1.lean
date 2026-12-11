import Theoretical.Semantic.SemanticGraphPH
import Paper.SemanticSigns
import Theoretical.Hierarchy.Toda.TodaRewire
import Theoretical.Hierarchy.Toda.TodaEmit

/-! E1: `Σ₂ᴾ`-completeness of single semantic sign existence (`SignExistsPos`,
`SignExistsNeg`) and `Π₂ᴾ`-completeness of full-history validity (`FullValid`). -/

namespace NPOracle.SemanticGraph

open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open CertificateVerifier BitEmit TodaExistential.Timed TodaExistential.Emit

/-! ### 1. Combinatorial equivalence between `Respects` and `HasPosSign` / `HasNegSign` -/

theorem updateHistory_self {q : Nat} {i : Fin q} (p : History i) (j : Fin i.val) (b : Bool) :
    updateHistory p j b j = b := by simp [updateHistory]

theorem updateHistory_ne {q : Nat} {i : Fin q} (p : History i) {j k : Fin i.val} (h : k ≠ j) (b : Bool) :
    updateHistory p j b k = p k := by simp [updateHistory, h]

theorem updateHistory_oneCoord {q : Nat} {i : Fin q} (p : History i) (j : Fin i.val) (a b : Bool) :
    OneCoordinate (updateHistory p j a) (updateHistory p j b) j :=
  fun k hk => by simp [updateHistory, hk]

theorem respects_iff_hasSigns {q : Nat} (G : SignedDAG q) (F : System q) :
    Respects G F ↔ (∀ i j, HasPosSign F i j → G.pos i j) ∧ (∀ i j, HasNegSign F i j → G.neg i j) := by
  rw [← semantic_signs_iff]
  constructor
  · intro hc
    refine ⟨fun i j ⟨p, h0, h1⟩ => ?_, fun i j ⟨p, h0, h1⟩ => ?_⟩
    · exact (hc i _ _ j (updateHistory_oneCoord p j false true) h0 h1).1
        (updateHistory_self p j false) (updateHistory_self p j true)
    · exact (hc i _ _ j (updateHistory_oneCoord p j true false) h1 h0).2
        (updateHistory_self p j true) (updateHistory_self p j false)
  · rintro ⟨hp, hn⟩ i p r j hsame hnp hr
    have hupd (b : Bool) (hpb : p j = b) : updateHistory p j b = p := by
      funext k; by_cases hk : k = j <;> simp [updateHistory, hk, hpb]
    have hupdr (b : Bool) (hrb : r j = b) : updateHistory p j b = r := by
      funext k; by_cases hk : k = j
      · subst hk; simp [updateHistory, hrb]
      · simp [updateHistory, hk, hsame k hk]
    exact ⟨fun hp0 hr1 => hp i j ⟨p, by rwa [hupd false hp0], by rwa [hupdr true hr1]⟩,
           fun hp1 hr0 => hn i j ⟨p, by rwa [hupdr false hr0], by rwa [hupd true hp1]⟩⟩

/-! ### 2. Helpers for `decodeSignQuery` and `updateHistory` in `BitEmit` -/

theorem isValidSignQuery_tests {A : Type} {s code : A → List Bool} (hc : Writes s code) :
    Tests s (fun a => (decodeSignQuery (code a)).isSome) := by
  let len := fun a => (indexOnes.apply false (code a)).length
  let r0 := fun a => (code a).drop (len a + 1)
  let fBits := fun a => (r0 a).take (len a)
  let rest := fun a => (r0 a).drop (len a)
  let iv := fun a => (indexOnes.apply false (rest a)).length
  let r1 := fun a => (rest a).drop (iv a + 1)
  let jv := fun a => (indexOnes.apply false (r1 a)).length
  let r2 := fun a => (r1 a).drop (jv a + 1)
  let q := fun a => (indexOnes.apply false (fBits a)).length
  have h1 := hasUnary_tests hc
  have hlen : Counts s len := hc.ones
  have hr0 : Writes s r0 := hc.drop (hlen.add (Counts.constant s 1))
  have hfit := hlen.le hr0.length
  have hfBits : Writes s fBits := hr0.take hlen
  have hrest : Writes s rest := hr0.drop hlen
  have hf := isValidRawSystem_tests hfBits
  have h2 := hasUnary_tests hrest
  have hiv : Counts s iv := hrest.ones
  have hr1 : Writes s r1 := hrest.drop (hiv.add (Counts.constant s 1))
  have h3 := hasUnary_tests hr1
  have hjv : Counts s jv := hr1.ones
  have hr2 : Writes s r2 := hr1.drop (hjv.add (Counts.constant s 1))
  have hemp := hr2.length.equal (Counts.constant s 0)
  have hq : Counts s q := hfBits.ones
  have hlti := hiv.lt hq
  have hltj := hjv.lt hiv
  refine (h1.and (hfit.and (hf.and (h2.and (h3.and (hemp.and (hlti.and hltj))))))).same fun a =>
    Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, decodeSignQuery, bind]
  cases hu0 : readUnary (code a) with
  | none => simp
  | some p0 =>
    obtain ⟨l, r0v⟩ := p0
    obtain ⟨hl, hr0e⟩ := readUnary_some_vals hu0
    have hl' : len a = l := hl
    have hr0' : r0 a = r0v := by dsimp [r0]; rw [hl', hr0e]
    have hfb : fBits a = r0v.take l := by dsimp [fBits]; rw [hr0', hl']
    have hrst : rest a = r0v.drop l := by dsimp [rest]; rw [hr0', hl']
    simp only [Option.isSome_some, true_and, Option.bind_some, hl', hr0']
    by_cases hle : l ≤ r0v.length
    · simp only [hle, true_and, ↓reduceIte]
      cases hF : RawSystem.decode (r0v.take l) with
      | none => simp [hfb, hF]
      | some F =>
        have hq' : q a = F.q := by
          dsimp [q]; rw [hfb, rawSystem_decode_exact hF, RawSystem.encode, List.append_assoc,
            first_ones, List.length_replicate]
        simp only [hfb, hF, Option.isSome_some, true_and, Option.bind_some, hq']
        cases hu1 : readUnary (r0v.drop l) with
        | none => simp [hrst, hu1]
        | some p1 =>
          obtain ⟨i, r1v⟩ := p1
          obtain ⟨hi, hr1e⟩ := readUnary_some_vals hu1
          have hi' : iv a = i := by dsimp [iv]; rw [hrst, hi]
          have hr1' : r1 a = r1v := by dsimp [r1]; rw [hi', hrst, hr1e]
          simp only [hrst, hu1, Option.isSome_some, true_and, Option.bind_some, hi']
          cases hu2 : readUnary r1v with
          | none => simp [hr1', hu2]
          | some p2 =>
            obtain ⟨j, r2v⟩ := p2
            obtain ⟨hj, hr2e⟩ := readUnary_some_vals hu2
            have hj' : jv a = j := by dsimp [jv]; rw [hr1', hj]
            have hr2' : r2 a = r2v := by dsimp [r2]; rw [hj', hr1', hr2e]
            simp only [hr1', hu2, Option.isSome_some, true_and, Option.bind_some, hj', hr2',
              List.length_eq_zero_iff]
            cases r2v with
            | cons _ _ => simp
            | nil =>
              simp only [true_and, List.isEmpty_nil, ↓reduceIte]
              by_cases hli : i < F.q <;> by_cases hlj : j < i <;> simp [hli, hlj]
    · simp [hle]

theorem updateHistory_writes {A : Type} {s : A → List Bool} {q : A → Nat}
    {i : ∀ a, Fin (q a)} (hi : Counts s (fun a => (i a).val))
    {p : ∀ a, History (i a)} (hp : Writes s (fun a => List.ofFn (p a)))
    {j : ∀ a, Fin (i a).val} (hj : Counts s (fun a => (j a).val)) (b : Bool) :
    Writes s (fun a => List.ofFn (updateHistory (p a) (j a) b)) := by
  let iv := fun a => (i a).val
  have col := Counts.column s iv
  have eqj := col.equal (hj.row iv)
  have pk := Tests.digit (f := fun z : Rows iv => p z.1) (hp.row iv) (fun z => z.2) col
  exact Writes.digits hi _ ((eqj.cond (Tests.fixed _ b) pk).same fun z => by
    simp [updateHistory, Fin.ext_iff])

def prefix_transcript {m n : Nat} (h : m ≤ n) (xs : List Bool) (hl : xs.length = n) :
    Transcript m :=
  fun i => xs.get ⟨i.val, by omega⟩

theorem prefix_transcript_ofFn {m n : Nat} (h : m ≤ n) (v : Transcript n) :
    List.ofFn (fun i : Fin m => v (i.castLE h)) = (List.ofFn v).take m := by
  apply List.ext_getElem
  · simp; exact h
  · intro i _ _; simp

theorem decodeSignQuery_len {bits : List Bool} {F : RawSystem} {i : Fin F.q} {j : Fin i.val}
    (h : decodeSignQuery bits = some ⟨F, i, j⟩) :
    F.encode.length ≤ bits.length ∧ F.q ≤ bits.length ∧ F.witnessBits ≤ bits.length ∧
      bits = encodeSignQuery F i.val j.val := by
  unfold decodeSignQuery at h
  simp only [bind] at h
  cases hu0 : readUnary bits with
  | none => rw [hu0] at h; cases h
  | some p0 =>
    obtain ⟨l, r0⟩ := p0
    rw [hu0, Option.bind_some] at h
    split_ifs at h with hle
    · cases hF : RawSystem.decode (r0.take l) with
      | none => rw [hF] at h; cases h
      | some F' =>
        rw [hF, Option.bind_some] at h
        cases hu1 : readUnary (r0.drop l) with
        | none => rw [hu1] at h; cases h
        | some p1 =>
          obtain ⟨iv, r1⟩ := p1
          rw [hu1, Option.bind_some] at h
          cases hu2 : readUnary r1 with
          | none => rw [hu2] at h; cases h
          | some p2 =>
            obtain ⟨jv, r2⟩ := p2
            rw [hu2, Option.bind_some] at h
            split_ifs at h with hemp hli hlj
            · simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
              obtain ⟨rfl, h2⟩ := h
              have he := eq_of_heq h2
              cases he
              have hFe := rawSystem_decode_exact hF
              have hr2 : r2 = [] := List.isEmpty_iff.mp (by assumption)
              subst hr2
              have hbits : bits = encodeSignQuery F' iv jv := by
                have hlen : l = F'.encode.length := by rw [← hFe, List.length_take, min_eq_left hle]
                rw [readUnary_prefix hu0, encodeSignQuery, frame, List.append_assoc, ← hlen, ← hFe]
                rw [show r0 = r0.take l ++ r0.drop l from (List.take_append_drop l r0).symm]
                rw [readUnary_prefix hu1, readUnary_prefix hu2, List.append_nil, hFe, hlen, List.take_left]
              have hqle := rawSystem_q_le_len F'
              have hwle := rawSystem_w_le_len F'
              have hfl : F'.encode.length ≤ bits.length := by
                rw [hbits, encodeSignQuery, frame, List.length_append, List.length_append]; omega
              exact ⟨hfl, hqle.trans hfl, hwle.trans hfl, hbits⟩

/-! ### 3. Membership proofs (`SignExistsPos`, `SignExistsNeg`, `FullValid`) -/

private theorem signExists_in_sigmaTwo (isPos : Bool) :
    InSigmaTwo (fun bits => if isPos then SignExistsPos bits else SignExistsNeg bits) := by
  let px : Polynomial Nat := X + X
  let py : Polynomial Nat := X
  let test (bits : List Bool) (x : Transcript (px.eval bits.length))
      (y : Transcript (py.eval bits.length)) : Bool :=
    match hdec : decodeSignQuery bits with
    | none => false
    | some ⟨F, i, j⟩ =>
      have hlen := decodeSignQuery_len hdec
      have hpx : px.eval bits.length = bits.length + bits.length := by simp [px]
      have hpy : py.eval bits.length = bits.length := by simp [py]
      let p : History i := fun k => x ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
      let w1 : Transcript F.witnessBits := fun k => x ⟨bits.length + k.val, by have := k.isLt; omega⟩
      let w0 : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; omega⟩
      (F.verify i).eval (Fin.append (updateHistory p j isPos) w1) &&
        !((F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0))
  have htest_none : ∀ {bits x y}, decodeSignQuery bits = none → test bits x y = false := by
    intro bits x y hn; dsimp only [test]; split
    · rfl
    · rename_i _ h'; rw [hn] at h'; cases h'
  have htest_some : ∀ {bits x y F i j} (hd : decodeSignQuery bits = some ⟨F, i, j⟩),
      test bits x y =
        (let hl := decodeSignQuery_len hd
         let p : History i := fun k => x ⟨k.val, by have := k.isLt; have := i.isLt; have := hl.2.1; simp [px]; omega⟩
         let w1 : Transcript F.witnessBits := fun k => x ⟨bits.length + k.val, by have := k.isLt; have := hl.2.2.1; simp [px]; omega⟩
         let w0 : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; have := hl.2.2.1; simp [py]; omega⟩
         (F.verify i).eval (Fin.append (updateHistory p j isPos) w1) &&
           !((F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0))) := by
    intro bits x y F i j hd; dsimp only [test]; split
    · rename_i h'; rw [hd] at h'; cases h'
    · rename_i F' i' j' h'; rw [hd] at h'; cases Option.some.inj h'; rfl
  refine UniformTwo.from_tests py px test ?_ ?_
  · let D := Σ bits : List Bool, Transcript (px.eval bits.length) × Transcript (py.eval bits.length)
    let src := fun a : D => beforeInput (beforeInput a.1 a.2.1) a.2.2
    obtain ⟨hux, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
      (r := fun a => List.ofFn a.2.2) (Writes.input src)
    obtain ⟨hb, hx⟩ := read_frame (w := fun a : D => a.1) (r := fun a => List.ofFn a.2.1) hux
    have hvalid := isValidSignQuery_tests hb
    let good := fun a : D => (decodeSignQuery a.1).isSome = true
    have htestGood : Tests (fun a : Subtype good => src a.1) (fun a => test a.1.1 a.1.2.1 a.1.2.2) := by
      let sub := fun a : Subtype good => a.1
      have hsb : Writes (fun a : Subtype good => src a.1) (fun a => a.1.1) := hb.reindex sub
      have hsx : Writes (fun a : Subtype good => src a.1) (fun a => List.ofFn a.1.2.1) := hx.reindex sub
      have hsy : Writes (fun a : Subtype good => src a.1) (fun a => List.ofFn a.1.2.2) := hy.reindex sub
      let entry (a : Subtype good) := (decodeSignQuery a.1.1).get a.2
      have hget (a : Subtype good) : decodeSignQuery a.1.1 = some (entry a) := (Option.some_get a.2).symm
      have hframe : Writes (fun a : Subtype good => src a.1)
          (fun a => frame (entry a).1.encode (unary (entry a).2.1.val ++ unary (entry a).2.2.val)) :=
        hsb.eq fun a => (decodeSignQuery_len (hget a)).2.2.2
      obtain ⟨hF, htail⟩ := read_frame hframe
      obtain ⟨hi, hjtail⟩ := Writes.splitUnary (n := fun a => (entry a).2.1.val) htail
      obtain ⟨hj, _⟩ := Writes.splitUnary (n := fun a => (entry a).2.2.val)
        (hjtail.eq fun a => (List.append_nil _).symm)
      obtain ⟨_, hwb, _⟩ := rawSystem_params_writes hF
      have hql (a : Subtype good) : (entry a).1.q ≤ a.1.1.length := (decodeSignQuery_len (hget a)).2.1
      have hwl (a : Subtype good) : (entry a).1.witnessBits ≤ a.1.1.length := (decodeSignQuery_len (hget a)).2.2.1
      let p (a : Subtype good) : History (entry a).2.1 := fun k =>
        a.1.2.1 ⟨k.val, by have := hql a; have := k.isLt; have := (entry a).2.1.isLt; simp [px]; omega⟩
      let w1 (a : Subtype good) : Transcript (entry a).1.witnessBits := fun k =>
        a.1.2.1 ⟨a.1.1.length + k.val, by have := hwl a; have := k.isLt; simp [px]; omega⟩
      let w0 (a : Subtype good) : Transcript (entry a).1.witnessBits := fun k =>
        a.1.2.2 ⟨k.val, by have := hwl a; have := k.isLt; simp [py]; omega⟩
      have hpW : Writes _ (fun a => List.ofFn (p a)) := (hsx.take hi).eq fun a => by
        apply List.ext_getElem
        · simp [px]; have := hql a; have := (entry a).2.1.isLt; omega
        · intro k _ _; simp [p]
      have hw1W : Writes _ (fun a => List.ofFn (w1 a)) := ((hsx.drop hsb.length).take hwb).eq fun a => by
        apply List.ext_getElem
        · simp [px]; exact hwl a
        · intro k _ _; simp [w1]
      have hw0W : Writes _ (fun a => List.ofFn (w0 a)) := (hsy.take hwb).eq fun a => by
        apply List.ext_getElem
        · simp [py]; exact hwl a
        · intro k _ _; simp [w0]
      have hp1 := updateHistory_writes hi hpW hj isPos
      have hp0 := updateHistory_writes hi hpW hj (!isPos)
      have ev1 := evalRawVerify_tests hF (fun a => (entry a).2.1) hi _ hp1 w1 hw1W
      have ev0 := evalRawVerify_tests hF (fun a => (entry a).2.1) hi _ hp0 w0 hw0W
      refine (ev1.and ev0.not).same fun a => ?_
      rw [htest_some (hget a)]; rfl
    refine Writes.decideCases (p := good) (hvalid.same fun a => by simp [good]) htestGood ?_
    exact (Tests.fixed _ false).same fun a =>
      (htest_none (Option.not_isSome_iff_eq_none.mp (by simpa [good] using a.2))).symm
  · intro bits
    cases hdec : decodeSignQuery bits with
    | none =>
      simp only [SignExistsPos, SignExistsNeg, hdec, reduceCtorEq, false_and, exists_false,
        ite_self, htest_none hdec, Bool.false_eq_true, not_false_eq_true, false_iff, not_forall, exists_const]
    | some entry =>
      obtain ⟨F, i, j⟩ := entry
      have hlen := decodeSignQuery_len hdec
      have hpx : px.eval bits.length = bits.length + bits.length := by simp [px]
      have hpy : py.eval bits.length = bits.length := by simp [py]
      have hGoal : (if isPos then HasPosSign F.system i j else HasNegSign F.system i j) ↔
          ∃ x, ∀ y, test bits x y = true := by
        have hT (x : Transcript (px.eval bits.length)) (y : Transcript (py.eval bits.length)) :
            test bits x y = true ↔
              (F.verify i).eval (Fin.append (updateHistory (fun k : Fin i.val => x ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩) j isPos)
                (fun k : Fin F.witnessBits => x ⟨bits.length + k.val, by have := k.isLt; omega⟩)) = true ∧
              (F.verify i).eval (Fin.append (updateHistory (fun k : Fin i.val => x ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩) j (!isPos))
                (fun k : Fin F.witnessBits => y ⟨k.val, by have := k.isLt; omega⟩)) ≠ true := by
          rw [htest_some hdec]; simp
        simp_rw [hT]
        constructor
        · intro hs
          obtain ⟨p, h1, h0⟩ : ∃ p : History i, F.system i (updateHistory p j isPos) ∧ ¬ F.system i (updateHistory p j (!isPos)) := by
            cases isPos with
            | true => obtain ⟨p, a, b⟩ := hs; exact ⟨p, b, a⟩
            | false => exact hs
          obtain ⟨w1, hw1⟩ := h1
          let x : Transcript (px.eval bits.length) := fun s =>
            if hs1 : s.val < i.val then p ⟨s.val, hs1⟩
            else if hs2 : bits.length ≤ s.val ∧ s.val - bits.length < F.witnessBits then w1 ⟨s.val - bits.length, hs2.2⟩
            else false
          refine ⟨x, fun y => ⟨?_, ?_⟩⟩
          · convert hw1 using 2
            have hp : (fun k : Fin i.val => x ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩) = p := by
              funext k; simp [x, k.isLt]
            have hw : (fun k : Fin F.witnessBits => x ⟨bits.length + k.val, by have := k.isLt; omega⟩) = w1 := by
              funext k
              have hnot : ¬ bits.length + k.val < i.val := by have := i.isLt; omega
              simp [x, hnot, k.isLt]
            rw [hp, hw]
          · intro hbad
            apply h0
            refine ⟨fun k => y ⟨k.val, by have := k.isLt; omega⟩, ?_⟩
            convert hbad using 2
            have hp : (fun k : Fin i.val => x ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩) = p := by
              funext k; simp [x, k.isLt]
            rw [hp]
        · rintro ⟨x, hx⟩
          let p : History i := fun k => x ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
          let w1 : Transcript F.witnessBits := fun k => x ⟨bits.length + k.val, by have := k.isLt; omega⟩
          have h1 : F.system i (updateHistory p j isPos) := ⟨w1, (hx (fun _ => false)).1⟩
          have h0 : ¬ F.system i (updateHistory p j (!isPos)) := by
            rintro ⟨w0, hw0⟩
            let y : Transcript (py.eval bits.length) := fun s =>
              if hs : s.val < F.witnessBits then w0 ⟨s.val, hs⟩ else false
            apply (hx y).2
            convert hw0 using 2
            have hy : (fun k : Fin F.witnessBits => y ⟨k.val, by have := k.isLt; omega⟩) = w0 := by
              funext k; simp [y, k.isLt]
            rw [hy]
          cases isPos with
          | true => exact ⟨p, h0, h1⟩
          | false => exact ⟨p, h1, h0⟩
      rw [← hGoal]
      cases isPos <;> simp [SignExistsPos, SignExistsNeg, hdec]

theorem posSign_in_sigmaTwo : InSigmaTwo SignExistsPos :=
  signExists_in_sigmaTwo true

theorem negSign_in_sigmaTwo : InSigmaTwo SignExistsNeg :=
  signExists_in_sigmaTwo false

theorem fullValid_in_piTwo : InPiTwo FullValid := by
  -- Use `1 + X + X + X + X` bits for `(isPos, i, j, p, w1)` and `X` bits for `w0`.
  let px : Polynomial Nat := C 1 + (X + (X + (X + X)))
  let py : Polynomial Nat := X
  let test (bits : List Bool) (x : Transcript (px.eval bits.length))
      (y : Transcript (py.eval bits.length)) : Bool :=
    match hdec : decodeGraphInstance bits with
    | none => true
    | some ⟨F, G⟩ =>
      have hsp := decodeGraphInstance_spec hdec
      have hFl : F.encode.length ≤ bits.length := by
        obtain ⟨gBits, hbits, _, _⟩ := hsp
        rw [hbits, frame, List.length_append, List.length_append]; omega
      have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
      have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
      have hpx : px.eval bits.length = 1 + (bits.length + (bits.length + (bits.length + bits.length))) := by simp [px]
      have hpy : py.eval bits.length = bits.length := by simp [py]
      let isPos := x ⟨0, by omega⟩
      let restX := (List.ofFn x).drop 1
      let iv := (indexOnes.apply false (restX.take bits.length)).length
      let jv := (indexOnes.apply false ((restX.drop bits.length).take bits.length)).length
      if hi : iv < F.q then
        if hj : jv < iv then
          let i : Fin F.q := ⟨iv, hi⟩
          let j : Fin i.val := ⟨jv, hj⟩
          let p : History i := fun k => x ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩
          let w1 : Transcript F.witnessBits := fun k => x ⟨1 + 3 * bits.length + k.val, by have := k.isLt; omega⟩
          let w0 : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; omega⟩
          !(if isPos then G.positive i j else G.negative i j) &&
            (F.verify i).eval (Fin.append (updateHistory p j isPos) w1) &&
            !((F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0))
        else false
      else false
  have htest_none : ∀ {bits x y}, decodeGraphInstance bits = none → test bits x y = true := by
    intro bits x y hn; dsimp only [test]; split
    · rfl
    · rename_i _ h'; rw [hn] at h'; cases h'
  have htest_some : ∀ {bits x y F G} (hd : decodeGraphInstance bits = some ⟨F, G⟩),
      test bits x y =
        (have hFl : F.encode.length ≤ bits.length := by
           obtain ⟨_, hb, _, _⟩ := decodeGraphInstance_spec hd
           rw [hb, frame, List.length_append, List.length_append]; omega
         have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
         have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
         have hpx : px.eval bits.length = 1 + (bits.length + (bits.length + (bits.length + bits.length))) := by simp [px]
         have hpy : py.eval bits.length = bits.length := by simp [py]
         let isPos := x ⟨0, by omega⟩
         let restX := (List.ofFn x).drop 1
         let iv := (indexOnes.apply false (restX.take bits.length)).length
         let jv := (indexOnes.apply false ((restX.drop bits.length).take bits.length)).length
         if hi : iv < F.q then
           if hj : jv < iv then
             let i : Fin F.q := ⟨iv, hi⟩
             let j : Fin i.val := ⟨jv, hj⟩
             let p : History i := fun k => x ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩
             let w1 : Transcript F.witnessBits := fun k => x ⟨1 + 3 * bits.length + k.val, by have := k.isLt; omega⟩
             let w0 : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; omega⟩
             !(if isPos then G.positive i j else G.negative i j) &&
               (F.verify i).eval (Fin.append (updateHistory p j isPos) w1) &&
               !((F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0))
           else false
         else false) := by
    intro bits x y F G hd; dsimp only [test]; split
    · rename_i h'; rw [hd] at h'; cases h'
    · rename_i F' G' h'; rw [hd] at h'; cases Option.some.inj h'; rfl
  refine UniformTwo.from_tests py px test ?_ ?_
  · let D := Σ bits : List Bool, Transcript (px.eval bits.length) × Transcript (py.eval bits.length)
    let src := fun a : D => beforeInput (beforeInput a.1 a.2.1) a.2.2
    obtain ⟨hux, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
      (r := fun a => List.ofFn a.2.2) (Writes.input src)
    obtain ⟨hb, hx⟩ := read_frame (w := fun a : D => a.1) (r := fun a => List.ofFn a.2.1) hux
    have hvalid := isValidGraphInstance_tests hb
    let good := fun a : D => (decodeGraphInstance a.1).isSome = true
    refine Writes.decideCases (p := good) (hvalid.same fun a => by simp [good]) ?_ ?_
    · let sub := fun a : Subtype good => a.1
      have hsb : Writes (fun a : Subtype good => src a.1) (fun a => a.1.1) := hb.reindex sub
      have hsx : Writes (fun a : Subtype good => src a.1) (fun a => List.ofFn a.1.2.1) := hx.reindex sub
      have hsy : Writes (fun a : Subtype good => src a.1) (fun a => List.ofFn a.1.2.2) := hy.reindex sub
      let entry (a : Subtype good) := (decodeGraphInstance a.1.1).get a.2
      have hget0 (a : Subtype good) : decodeGraphInstance a.1.1 = some (entry a) := (Option.some_get a.2).symm
      let gBitsOf (a : Subtype good) := Classical.choose (decodeGraphInstance_spec (hget0 a))
      have hgSpec (a : Subtype good) := Classical.choose_spec (decodeGraphInstance_spec (hget0 a))
      have hframe : Writes (fun a : Subtype good => src a.1)
          (fun a => frame (entry a).1.encode (gBitsOf a)) := hsb.eq fun a => (hgSpec a).1
      obtain ⟨hF, hgW⟩ := read_frame hframe
      obtain ⟨hq, hwb, _⟩ := rawSystem_params_writes hF
      let restX := fun a : Subtype good => (List.ofFn a.1.2.1).drop 1
      let iv := fun a : Subtype good => (indexOnes.apply false ((restX a).take a.1.1.length)).length
      let jv := fun a : Subtype good => (indexOnes.apply false (((restX a).drop a.1.1.length).take a.1.1.length)).length
      have hrx : Writes _ restX := hsx.drop (Counts.constant _ 1)
      have hiv : Counts _ iv := (hrx.take hsb.length).ones
      have hjv : Counts _ jv := ((hrx.drop hsb.length).take hsb.length).ones
      let inBounds := fun a : Subtype good => iv a < (entry a).1.q ∧ jv a < iv a
      refine Writes.decideCases (p := inBounds)
        (((hiv.lt hq).and (hjv.lt hiv)).same fun a => by simp [inBounds]) ?_ ?_
      · let sb2 := fun a : Subtype inBounds => a.1
        have hF2 := hF.reindex sb2
        have hg2 := hgW.reindex sb2
        have hq2 := hq.reindex sb2
        have hwb2 := hwb.reindex sb2
        have hsb2 := hsb.reindex sb2
        have hsx2 := hsx.reindex sb2
        have hsy2 := hsy.reindex sb2
        have hiv2 := hiv.reindex sb2
        have hjv2 := hjv.reindex sb2
        let iOf (a : Subtype inBounds) : Fin (entry a.1).1.q := ⟨iv a.1, a.2.1⟩
        let jOf (a : Subtype inBounds) : Fin (iOf a).val := ⟨jv a.1, a.2.2⟩
        have hFl (a : Subtype inBounds) : (entry a.1).1.encode.length ≤ a.1.1.1.length := by
          have h : a.1.1.1 = frame (entry a.1).1.encode (gBitsOf a.1) := (hgSpec a.1).1
          rw [h, frame, List.length_append, List.length_append]; omega
        let isPosOf (a : Subtype inBounds) : Bool := a.1.1.2.1 ⟨0, by simp [px]⟩
        let pOf (a : Subtype inBounds) : History (iOf a) := fun k =>
          a.1.1.2.1 ⟨1 + 2 * a.1.1.1.length + k.val, by
            have := (rawSystem_q_le_len _).trans (hFl a); have := k.isLt; have := a.2.1; simp [px]; omega⟩
        let w1Of (a : Subtype inBounds) : Transcript (entry a.1).1.witnessBits := fun k =>
          a.1.1.2.1 ⟨1 + 3 * a.1.1.1.length + k.val, by
            have := (rawSystem_w_le_len _).trans (hFl a); have := k.isLt; simp [px]; omega⟩
        let w0Of (a : Subtype inBounds) : Transcript (entry a.1).1.witnessBits := fun k =>
          a.1.1.2.2 ⟨k.val, by
            have := (rawSystem_w_le_len _).trans (hFl a); have := k.isLt; simp [py]; omega⟩
        have hisPos : Tests _ isPosOf := hsx2.head.same fun a => by
          dsimp only [isPosOf, sb2, sub]
          rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [px])]
          simp
        have hpW : Writes _ (fun a => List.ofFn (pOf a)) :=
          ((hsx2.drop ((Counts.constant _ 1).add ((Counts.constant _ 2).mul hsb2.length))).take hiv2).eq fun a => by
            apply List.ext_getElem
            · simp [px, sb2, iOf]; have := (rawSystem_q_le_len _).trans (hFl a); have := a.2.1; omega
            · intro k _ _; simp [pOf, sb2]
        have hw1W : Writes _ (fun a => List.ofFn (w1Of a)) :=
          ((hsx2.drop ((Counts.constant _ 1).add ((Counts.constant _ 3).mul hsb2.length))).take hwb2).eq fun a => by
            apply List.ext_getElem
            · simp [px, sb2]; have := (rawSystem_w_le_len _).trans (hFl a); omega
            · intro k _ _; simp [w1Of, sb2]
        have hw0W : Writes _ (fun a => List.ofFn (w0Of a)) := (hsy2.take hwb2).eq fun a => by
          apply List.ext_getElem
          · simp [py, sb2]; exact (rawSystem_w_le_len _).trans (hFl a)
          · intro k _ _; simp [w0Of, sb2]
        have gPos := readSign_pos_tests hq2 hg2 iOf jOf hiv2 hjv2
        have gNeg := readSign_neg_tests hq2 hg2 iOf jOf hiv2 hjv2
        have pT := updateHistory_writes (i := iOf) hiv2 (p := pOf) hpW (j := jOf) hjv2 true
        have pF := updateHistory_writes (i := iOf) hiv2 (p := pOf) hpW (j := jOf) hjv2 false
        have eT1 := evalRawVerify_tests hF2 iOf hiv2 _ pT w1Of hw1W
        have eF0 := evalRawVerify_tests hF2 iOf hiv2 _ pF w0Of hw0W
        have eF1 := evalRawVerify_tests hF2 iOf hiv2 _ pF w1Of hw1W
        have eT0 := evalRawVerify_tests hF2 iOf hiv2 _ pT w0Of hw0W
        have hposC := (gPos.not.and eT1).and eF0.not
        have hnegC := (gNeg.not.and eF1).and eT0.not
        refine (hisPos.cond hposC hnegC).same fun a => ?_
        have hGeq : (entry a.1).2 = ThresholdEncoding.readSigns (entry a.1).1.q (gBitsOf a.1) := (hgSpec a.1).2.2
        dsimp only
        rw [htest_some (hget0 a.1)]
        dsimp only
        symm
        split
        · split
          · dsimp only [sb2, sub]
            rw [← hGeq]
            cases his : isPosOf a <;>
              (dsimp only [isPosOf] at his; simp only [his, Bool.false_eq_true, ↓reduceIte]; rfl)
          · rename_i _ h2; exact (h2 a.2.2).elim
        · rename_i h1; exact (h1 a.2.1).elim
      · exact (Tests.fixed _ false).same fun a => by
          dsimp only
          rw [htest_some (hget0 a.1)]
          dsimp only
          symm
          split
          · split
            · rename_i h1 h2; exact (a.2 ⟨h1, h2⟩).elim
            · rfl
          · rfl
    · exact (Tests.fixed _ true).same fun a =>
        (htest_none (Option.not_isSome_iff_eq_none.mp (by simpa [good] using a.2))).symm
  · intro bits
    cases hdec : decodeGraphInstance bits with
    | none =>
      simp [FullValid, hdec, htest_none hdec]
    | some entry =>
      obtain ⟨F, G⟩ := entry
      obtain ⟨gBits, hbits, _, _⟩ := decodeGraphInstance_spec hdec
      have hFl : F.encode.length ≤ bits.length := by
        rw [hbits, frame, List.length_append, List.length_append]; omega
      have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
      have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
      have hpx : px.eval bits.length = 1 + (bits.length + (bits.length + (bits.length + bits.length))) := by simp [px]
      have hpy : py.eval bits.length = bits.length := by simp [py]
      have hnot : (¬ FullValid bits) ↔
          ∃ (i : Fin F.q) (j : Fin i.val),
            (G.positive i j = false ∧ HasPosSign F.system i j) ∨
            (G.negative i j = false ∧ HasNegSign F.system i j) := by
        simp only [FullValid, hdec, Option.some.injEq, exists_eq_left', respects_iff_hasSigns, Signs.graph,
          not_and_or, not_forall]
        constructor
        · rintro (⟨i, j, hs, hg⟩ | ⟨i, j, hs, hg⟩)
          · exact ⟨i, j, Or.inl ⟨Bool.eq_false_iff.mpr hg, hs⟩⟩
          · exact ⟨i, j, Or.inr ⟨Bool.eq_false_iff.mpr hg, hs⟩⟩
        · rintro ⟨i, j, ⟨hg, hs⟩ | ⟨hg, hs⟩⟩
          · exact Or.inl ⟨i, j, hs, by simp [hg]⟩
          · exact Or.inr ⟨i, j, hs, by simp [hg]⟩
      rw [hnot]
      constructor
      · rintro ⟨i, j, hcase⟩
        obtain ⟨isPos, p, hgBad, ⟨w1, hw1⟩, hno⟩ : ∃ (isPos : Bool) (p : History i),
            (if isPos then G.positive i j else G.negative i j) = false ∧
            (∃ w1, (F.verify i).eval (Fin.append (updateHistory p j isPos) w1) = true) ∧
            (∀ w0, (F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0) ≠ true) := by
          rcases hcase with ⟨hg, p, h0, w1, hw1⟩ | ⟨hg, p, ⟨w1, hw1⟩, h0⟩
          · exact ⟨true, p, hg, ⟨w1, hw1⟩, fun w0 h => h0 ⟨w0, h⟩⟩
          · exact ⟨false, p, hg, ⟨w1, hw1⟩, fun w0 h => h0 ⟨w0, h⟩⟩
        let x' : Transcript (px.eval bits.length) := fun s =>
          if s.val = 0 then isPos
          else if s.val - 1 < bits.length then decide (s.val - 1 < i.val)
          else if s.val - 1 < 2 * bits.length then decide (s.val - 1 - bits.length < j.val)
          else if s.val - 1 < 3 * bits.length then
            if hk : s.val - 1 - 2 * bits.length < i.val then p ⟨s.val - 1 - 2 * bits.length, hk⟩ else false
          else if hk : s.val - 1 - 3 * bits.length < F.witnessBits then w1 ⟨s.val - 1 - 3 * bits.length, hk⟩ else false
        have hones (m : Nat) (hm : m < bits.length) :
            (indexOnes.apply false (List.ofFn fun k : Fin bits.length => decide (k.val < m))).length = m := by
          have heq : (List.ofFn fun k : Fin bits.length => decide (k.val < m)) =
              unary m ++ List.replicate (bits.length - m - 1) false := by
            apply List.ext_getElem
            · simp [unary_length]; omega
            · intro k _ _
              by_cases hkm : k < m
              · rw [List.getElem_append_left (by simp [unary_length]; omega)]
                simp [unary, hkm, List.getElem_append_left]
              · by_cases hke : k = m
                · subst hke
                  rw [List.getElem_append_left (by simp [unary_length])]
                  simp [unary, List.getElem_append_right]
                · rw [List.getElem_append_right (by simp [unary_length]; omega)]
                  simp [hkm]
          rw [heq, first_ones, List.length_replicate]
        have hiEq : (indexOnes.apply false (((List.ofFn x').drop 1).take bits.length)).length = i.val := by
          have : ((List.ofFn x').drop 1).take bits.length =
              List.ofFn fun k : Fin bits.length => decide (k.val < i.val) := by
            apply List.ext_getElem
            · simp [hpx]
            · intro k h1 _
              have hk : k < bits.length := by simpa [hpx] using h1
              simp [x', hk]
          rw [this]; exact hones i.val (i.isLt.trans_le hq)
        have hjEq : (indexOnes.apply false ((((List.ofFn x').drop 1).drop bits.length).take bits.length)).length = j.val := by
          have : (((List.ofFn x').drop 1).drop bits.length).take bits.length =
              List.ofFn fun k : Fin bits.length => decide (k.val < j.val) := by
            apply List.ext_getElem
            · simp [hpx]; omega
            · intro k h1 _
              have hk : k < bits.length := by simp [hpx] at h1; omega
              simp [x', show ¬ bits.length + k < bits.length by omega, show bits.length + k < 2 * bits.length by omega]
          rw [this]; exact hones j.val ((j.isLt.trans i.isLt).trans_le hq)
        refine ⟨x', fun y => ?_⟩
        rw [htest_some hdec]; dsimp only
        have his0 : x' ⟨0, by omega⟩ = isPos := rfl
        have hpEq : ∀ (iv' : Nat) (he : iv' = i.val) (hi' : iv' < F.q),
            (fun k : Fin iv' => x' ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩) =
            fun k => p (k.cast he) := by
          intro iv' he _; subst he; funext k
          have hki : k.val < i.val := k.isLt
          have h0 : 1 + 2 * bits.length + k.val ≠ 0 := by omega
          have h1 : ¬ 2 * bits.length + k.val < bits.length := by omega
          have h2 : ¬ 2 * bits.length + k.val < 2 * bits.length := by omega
          have h3 : 2 * bits.length + k.val < 3 * bits.length := by omega
          simp [x', h1, h2, h3, hki, show 1 + 2 * bits.length + k.val - 1 = 2 * bits.length + k.val by omega]
        have hw1Eq : (fun k : Fin F.witnessBits => x' ⟨1 + 3 * bits.length + k.val, by have := k.isLt; omega⟩) = w1 := by
          funext k
          simp [x', show 1 + 3 * bits.length + k.val - 1 = 3 * bits.length + k.val by omega,
            show ¬ 3 * bits.length + k.val < bits.length by omega,
            show ¬ 3 * bits.length + k.val < 2 * bits.length by omega,
            show ¬ 3 * bits.length + k.val < 3 * bits.length by omega, k.isLt]
        have hpEq' : (fun k : Fin i.val => x' ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩) = p := by
          simpa using hpEq i.val rfl i.isLt
        have haux : ∀ (iv' jv' : Nat), iv' = i.val → jv' = j.val →
            (if hi : iv' < F.q then
              if hj : jv' < iv' then
                (!if isPos then G.positive ⟨iv', hi⟩ ⟨jv', hj⟩ else G.negative ⟨iv', hi⟩ ⟨jv', hj⟩) &&
                  (F.verify ⟨iv', hi⟩).eval (Fin.append (updateHistory
                    (fun k : Fin iv' => x' ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩) ⟨jv', hj⟩ isPos)
                    (fun k : Fin F.witnessBits => x' ⟨1 + 3 * bits.length + k.val, by have := k.isLt; omega⟩)) &&
                  !((F.verify ⟨iv', hi⟩).eval (Fin.append (updateHistory
                    (fun k : Fin iv' => x' ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩) ⟨jv', hj⟩ (!isPos))
                    (fun k => y ⟨k.val, by have := k.isLt; omega⟩)))
              else false
            else false) = true := by
          rintro _ _ rfl rfl
          rw [dite_eq_left i.isLt, dite_eq_left j.isLt]
          dsimp only
          rw [hpEq', hw1Eq]
          simp only [Fin.eta, hgBad, Bool.not_false, Bool.true_and, hw1, Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr (hno _)
        rw [his0]
        exact haux _ _ hiEq hjEq
      · rintro ⟨x, hx⟩
        let isPos := x ⟨0, by omega⟩
        let iv := (indexOnes.apply false (((List.ofFn x).drop 1).take bits.length)).length
        let jv := (indexOnes.apply false ((((List.ofFn x).drop 1).drop bits.length).take bits.length)).length
        have htest_at (y : Transcript (py.eval bits.length)) :
            (if hi : iv < F.q then
              if hj : jv < iv then
                let i : Fin F.q := ⟨iv, hi⟩
                let j : Fin i.val := ⟨jv, hj⟩
                let p : History i := fun k => x ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩
                let w1 : Transcript F.witnessBits := fun k => x ⟨1 + 3 * bits.length + k.val, by have := k.isLt; omega⟩
                let w0 : Transcript F.witnessBits := fun k => y ⟨k.val, by have := k.isLt; omega⟩
                !(if isPos then G.positive i j else G.negative i j) &&
                  (F.verify i).eval (Fin.append (updateHistory p j isPos) w1) &&
                  !((F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0))
              else false
            else false) = true := by
          have hy := hx y; rwa [htest_some hdec] at hy
        have h0 := htest_at (fun _ => false)
        by_cases hi : iv < F.q
        · rw [dite_eq_left hi] at h0; dsimp only at h0
          by_cases hj : jv < iv
          · rw [dite_eq_left hj] at h0
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
            let i : Fin F.q := ⟨iv, hi⟩
            let j : Fin i.val := ⟨jv, hj⟩
            let p : History i := fun k => x ⟨1 + 2 * bits.length + k.val, by have := k.isLt; omega⟩
            let w1 : Transcript F.witnessBits := fun k => x ⟨1 + 3 * bits.length + k.val, by have := k.isLt; omega⟩
            have hno : ∀ w0 : Transcript F.witnessBits,
                (F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0) ≠ true := by
              intro w0 hw0
              let y : Transcript (py.eval bits.length) := fun s =>
                if hs : s.val < F.witnessBits then w0 ⟨s.val, hs⟩ else false
              have hy := htest_at y
              rw [dite_eq_left hi, dite_eq_left hj] at hy
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
              have hyEq : (fun k : Fin F.witnessBits => y ⟨k.val, by have := k.isLt; omega⟩) = w0 := by
                funext k; simp [y, k.isLt]
              have hbad : (F.verify i).eval (Fin.append (updateHistory p j (!isPos)) w0) = false := by
                simpa [hyEq] using hy.2
              exact Bool.noConfusion (hw0.symm.trans hbad)
            refine ⟨i, j, ?_⟩
            cases his : isPos <;> simp only [his] at h0 hno
            · exact Or.inr ⟨h0.1.1, p, ⟨w1, h0.1.2⟩, fun ⟨w0, hw0⟩ => hno w0 hw0⟩
            · exact Or.inl ⟨h0.1.1, p, fun ⟨w0, hw0⟩ => hno w0 hw0, ⟨w1, h0.1.2⟩⟩
          · simp [hj] at h0
        · simp [hi] at h0

/-! ### 4. Hardness proofs (`SignExistsPos`, `SignExistsNeg`, `FullValid`) -/

/-- Control-bit gadget `f(c, x) = (c ⊕ negCtrl) ∨ ∃ y, φ(x, y)`. -/
def controlRaw {nx ny : Nat} (negCtrl : Bool) (φ : UnboundedFormula (Fin (nx + ny))) : RawSystem where
  q := nx + 2
  witnessBits := ny
  verify i :=
    if h : i.val = nx + 1 then
      let cWire : UnboundedFormula (Fin (i.val + ny)) := .input ⟨0, by omega⟩
      let ctrl := if negCtrl then UnboundedFormula.neg cWire else cWire
      let body := φ.renameInputs fun a => ⟨a.val + 1, by omega⟩
      BooleanCircuit.ofFormula (ctrl.either body)
    else
      BooleanCircuit.constant (i.val + ny) true

theorem controlRaw_writes {A : Type} {s : A → List Bool} (negCtrl : Bool)
    {nx ny : A → Nat} (hnx : Counts s nx) (hny : Counts s ny)
    (φ : ∀ a, UnboundedFormula (Fin (nx a + ny a)))
    (hφ : Writes s (fun a => encodeFormula (φ a))) :
    Writes s (fun a => (controlRaw negCtrl (φ a)).encode) := by
  let q := fun a => nx a + 2
  have hq : Counts s q := hnx.add (Counts.constant s 2)
  refine rawSystem_encode_writes hq hny (fun a i => (controlRaw negCtrl (φ a)).verify i) ?_
  have col := Counts.column s q
  have rnx := hnx.row q
  have rny := hny.row q
  have isLast := col.equal (rnx.add (Counts.constant _ 1))
  let ctrlBits : List Bool :=
    if negCtrl then [false, true, true, false, true, false, false]
    else [false, true, false, false]
  have hmap : MapIndex (rowInput s q) (fun _ k => k + 1) :=
    fun _ _ _ _ _ hi => hi.add (Counts.constant _ 1)
  have bodyCode : Writes (rowInput s q) (fun z =>
      Rewire.run (fun k => k + 1) .tag (encodeFormula (φ z.1))) :=
    Rewire.writer hmap (hφ.row q)
  have targetCode : Writes (rowInput s q) (fun z =>
      unary 1 ++ unary (z.2.val + ny z.1) ++
        ([true, false, true] ++ unary 2 ++ (ctrlBits ++
          Rewire.run (fun k => k + 1) .tag (encodeFormula (φ z.1))))) :=
    ((Writes.fixed _ (unary 1)).append (col.add rny).unary).append
      (((Writes.fixed _ ([true, false, true] ++ unary 2 ++ ctrlBits)).append bodyCode).eq fun _ => by
        simp [List.append_assoc])
  have constCode : Writes (rowInput s q) (fun z =>
      encodeCircuit (BooleanCircuit.constant (z.2.val + ny z.1) true)) :=
    ((Writes.fixed _ (unary 1)).append (col.add rny).unary).append (Writes.fixed _ [false, false, true])
  refine (Writes.branch isLast targetCode constCode).eq fun z => ?_
  have hrew (hz : z.2.val = nx z.1 + 1) :
      Rewire.run (fun k => k + 1) .tag (encodeFormula (φ z.1)) =
        encodeFormula ((φ z.1).renameInputs fun a => (⟨a.val + 1, by omega⟩ : Fin (z.2.val + ny z.1))) := by
    rw [← code_fin, ← List.append_nil (code Fin.val (φ z.1)), Rewire.run_code]
    simp only [Rewire.run, List.append_nil, ← code_fin, code_rename]
    rfl
  by_cases hz : z.2.val = nx z.1 + 1
  · have hv : (controlRaw negCtrl (φ z.1)).verify z.2 =
        BooleanCircuit.ofFormula
          ((if negCtrl then UnboundedFormula.neg (.input ⟨0, by omega⟩)
            else (.input ⟨0, by omega⟩ : UnboundedFormula (Fin (z.2.val + ny z.1)))).either
           ((φ z.1).renameInputs fun a => ⟨a.val + 1, by omega⟩)) := by
      dsimp only [controlRaw]; exact dite_eq_left hz
    rw [hv, show (if decide (z.2.val = nx z.1 + 1) = true then _ else _) = _ from ite_eq_left (decide_eq_true hz)]
    rw [hrew hz]
    cases negCtrl <;>
      simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula, List.finRange_succ,
        UnboundedFormula.either, encodeFormula, ctrlBits, List.append_assoc, unary]
  · simp [hz, controlRaw]

private theorem controlRaw_sign_iff {nx ny : Nat} (negCtrl : Bool)
    (φ : UnboundedFormula (Fin (nx + ny))) :
    (∃ x : Transcript nx, ∀ y : Transcript ny, φ.eval (Fin.append x y) = false) ↔
      let t : Fin (controlRaw negCtrl φ).q := ⟨nx + 1, by simp [controlRaw]⟩
      let c : Fin t.val := ⟨0, by simp [t]⟩
      ∃ p : History t,
        (controlRaw negCtrl φ).system t (updateHistory p c (!negCtrl)) ∧
        ¬ (controlRaw negCtrl φ).system t (updateHistory p c negCtrl) := by
  dsimp only
  simp only [RawSystem.system, controlRaw, ↓reduceDIte, BooleanCircuit.eval_ofFormula,
    UnboundedFormula.eval_either, UnboundedFormula.rename_inputs_eval]
  have hctrl (p : History (⟨nx + 1, Nat.lt_succ_self (nx + 1)⟩ : Fin (nx + 2))) (b : Bool) (y : Transcript ny) :
      (if negCtrl then UnboundedFormula.neg (.input ⟨0, by omega⟩)
        else (.input ⟨0, by omega⟩ : UnboundedFormula (Fin (nx + 1 + ny)))).eval
        (Fin.append (updateHistory p ⟨0, Nat.zero_lt_succ nx⟩ b) y) = (b != negCtrl) := by
    have h0 : Fin.append (updateHistory p ⟨0, Nat.zero_lt_succ nx⟩ b) y
        (Fin.castAdd ny ⟨0, Nat.zero_lt_succ nx⟩) = b :=
      (Fin.append_left _ _ _).trans (updateHistory_self p _ b)
    cases negCtrl <;> simp only [↓reduceIte, Bool.false_eq_true, UnboundedFormula.eval_neg,
      UnboundedFormula.eval_input, Bool.bne_false, Bool.bne_true]
    · exact h0
    · exact congrArg not h0
  have happ (p : History (⟨nx + 1, Nat.lt_succ_self (nx + 1)⟩ : Fin (nx + 2))) (b : Bool) (y : Transcript ny) :
      (fun a : Fin (nx + ny) =>
        Fin.append (updateHistory p ⟨0, Nat.zero_lt_succ nx⟩ b) y ⟨a.val + 1, by have := a.isLt; dsimp; omega⟩) =
      Fin.append (fun k : Fin nx => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) y := by
    funext a
    by_cases ha : a.val < nx
    · have hl := Fin.append_left (updateHistory p ⟨0, Nat.zero_lt_succ nx⟩ b) y ⟨a.val + 1, Nat.succ_lt_succ ha⟩
      have hr := Fin.append_left (fun k : Fin nx => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) y ⟨a.val, ha⟩
      change Fin.append _ _ (Fin.castAdd ny ⟨a.val + 1, Nat.succ_lt_succ ha⟩) =
        Fin.append _ _ (Fin.castAdd ny ⟨a.val, ha⟩)
      rw [hl, hr]; simp [updateHistory, Fin.ext_iff]
    · have hl := Fin.append_right (updateHistory p ⟨0, Nat.zero_lt_succ nx⟩ b) y ⟨a.val - nx, by have := a.isLt; omega⟩
      have hr := Fin.append_right (fun k : Fin nx => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) y ⟨a.val - nx, by have := a.isLt; omega⟩
      have ha1 : (⟨a.val + 1, by have := a.isLt; dsimp; omega⟩ : Fin ((⟨nx + 1, Nat.lt_succ_self (nx + 1)⟩ : Fin (nx + 2)).val + ny)) =
          Fin.natAdd _ ⟨a.val - nx, by have := a.isLt; omega⟩ := Fin.ext (by dsimp; omega)
      have ha2 : Fin.natAdd nx ⟨a.val - nx, by have := a.isLt; omega⟩ = a := Fin.ext (by dsimp; omega)
      rw [ha1, hl, ← hr, ha2]
  constructor
  · rintro ⟨x, hx⟩
    let p : History (⟨nx + 1, Nat.lt_succ_self (nx + 1)⟩ : Fin (nx + 2)) :=
      fun k => if hk : k.val = 0 then false else x ⟨k.val - 1, by have := k.isLt; dsimp at this; omega⟩
    refine ⟨p, ⟨fun _ => false, ?_⟩, ?_⟩
    · rw [hctrl]; cases negCtrl <;> rfl
    · rintro ⟨y, hy⟩
      rw [hctrl, happ] at hy
      have hpx : (fun k : Fin nx => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = x := by
        funext k; simp [p]
      rw [hpx, hx y] at hy
      cases negCtrl <;> cases hy
  · rintro ⟨p, _, h0⟩
    refine ⟨fun k => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, fun y => Bool.eq_false_iff.mpr fun hy => h0 ⟨y, ?_⟩⟩
    rw [hctrl, happ, hy]; cases negCtrl <;> rfl

theorem posSign_sigmaTwo_hard {L : List Bool → Prop} (hL : InSigmaTwo L) :
    ManyOneReduces L SignExistsPos := by
  obtain ⟨px, py, φ, hC, hiff⟩ := sigmaTwo_qbf hL
  have hpx := (Writes.input (id : List Bool → List Bool)).length.eval px
  have hpy := (Writes.input (id : List Bool → List Bool)).length.eval py
  have hraw := controlRaw_writes false hpx hpy φ (Writes.from_function hC id)
  obtain ⟨G, hG⟩ := mkFrame hraw (((hpx.add (Counts.constant _ 1)).unary).append (Writes.fixed _ (unary 0)))
  refine ⟨G, fun w => ?_⟩
  rw [show G.generate w = encodeSignQuery (controlRaw false (φ w)) (px.eval w.length + 1) 0 from hG w,
    SignExistsPos]
  let t : Fin (controlRaw false (φ w)).q := ⟨px.eval w.length + 1, by simp [controlRaw]⟩
  let c : Fin t.val := ⟨0, by simp [t]⟩
  rw [decodeSignQuery_encode (controlRaw false (φ w)) t c]
  simp only [Option.some.injEq, exists_eq_left', hiff w, HasPosSign]
  exact (controlRaw_sign_iff false (φ w)).trans (by constructor <;> rintro ⟨p, a, b⟩ <;> exact ⟨p, b, a⟩)

theorem negSign_sigmaTwo_hard {L : List Bool → Prop} (hL : InSigmaTwo L) :
    ManyOneReduces L SignExistsNeg := by
  obtain ⟨px, py, φ, hC, hiff⟩ := sigmaTwo_qbf hL
  have hpx := (Writes.input (id : List Bool → List Bool)).length.eval px
  have hpy := (Writes.input (id : List Bool → List Bool)).length.eval py
  have hraw := controlRaw_writes true hpx hpy φ (Writes.from_function hC id)
  obtain ⟨G, hG⟩ := mkFrame hraw (((hpx.add (Counts.constant _ 1)).unary).append (Writes.fixed _ (unary 0)))
  refine ⟨G, fun w => ?_⟩
  rw [show G.generate w = encodeSignQuery (controlRaw true (φ w)) (px.eval w.length + 1) 0 from hG w,
    SignExistsNeg]
  let t : Fin (controlRaw true (φ w)).q := ⟨px.eval w.length + 1, by simp [controlRaw]⟩
  let c : Fin t.val := ⟨0, by simp [t]⟩
  rw [decodeSignQuery_encode (controlRaw true (φ w)) t c]
  simp only [Option.some.injEq, exists_eq_left', hiff w, HasNegSign]
  exact controlRaw_sign_iff true (φ w)

/-- Reduction for both E1 (`FullValid`) and E5 (`RelValid`): `controlRaw false` paired with
the complete graph minus `+(t, 0)`. -/
theorem controlGraph_piTwo_hard {L : List Bool → Prop} (hL : InPiTwo L) :
    ∃ G : Generator, ∀ w : List Bool,
      ∃ (F : RawSystem) (sg : Signs F.q),
        G.generate w = encodeGraphInstance F sg ∧
        (L w ↔ Respects sg.graph F.system) ∧
        (L w ↔ RelativeValid sg.graph F.system) := by
  obtain ⟨px, py, φ, hC, hiff⟩ := sigmaTwo_qbf hL
  let q := fun w : List Bool => px.eval w.length + 2
  have hpx := (Writes.input (id : List Bool → List Bool)).length.eval px
  have hpy := (Writes.input (id : List Bool → List Bool)).length.eval py
  have hq : Counts (id : List Bool → List Bool) q := hpx.add (Counts.constant _ 2)
  have hraw := controlRaw_writes false hpx hpy φ (Writes.from_function hC id)
  let sg (w : List Bool) : Signs (controlRaw false (φ w)).q :=
    eraseSign (fullSigns (q w)) ⟨px.eval w.length + 1, Nat.lt_succ_self _⟩ ⟨0, Nat.zero_lt_succ _⟩ true
  let q2 := fun w : List Bool => q w * q w
  have col := Counts.column (id : List Bool → List Bool) q2
  have rq := hq.row q2
  have rpx := hpx.row q2
  have ci := col.div rq
  have cj := col.mod rq
  have hlt := cj.lt ci
  have isDrop := (ci.equal (rpx.add (Counts.constant _ 1))).and (cj.equal (Counts.constant _ 0))
  have hsgW : Writes (id : List Bool → List Bool) (fun w => encodeSigns (sg w)) :=
    encodeSigns_writes hq sg
      ((hlt.and isDrop.not).same fun z => by
        dsimp only [sg, eraseSign, fullSigns]
        have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / q z.1 := rfl
        have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % q z.1 := rfl
        rw [h1, h2]
        by_cases h : z.2.val % q z.1 < z.2.val / q z.1 <;> simp [h])
      (hlt.same fun z => by
        dsimp only [sg, eraseSign, fullSigns]
        have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / q z.1 := rfl
        have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % q z.1 := rfl
        rw [h1, h2]
        by_cases h : z.2.val % q z.1 < z.2.val / q z.1 <;> simp [h])
  obtain ⟨Gen, hGen⟩ := mkFrame hraw hsgW
  refine ⟨Gen, fun w => ?_⟩
  have hResp : L w ↔ Respects (sg w).graph (controlRaw false (φ w)).system := by
    have hno : (¬ L w) ↔ HasPosSign (controlRaw false (φ w)).system
        ⟨px.eval w.length + 1, by simp [controlRaw]⟩ ⟨0, by simp⟩ := by
      rw [hiff w, HasPosSign]
      exact (controlRaw_sign_iff false (φ w)).trans (by constructor <;> rintro ⟨p, a, b⟩ <;> exact ⟨p, b, a⟩)
    rw [respects_iff_hasSigns (sg w).graph (controlRaw false (φ w)).system, Signs.graph]
    constructor
    · intro hLw
      refine ⟨fun i j hs => ?_, fun i j _ => by simp [sg, eraseSign, fullSigns]⟩
      simp only [sg, eraseSign, fullSigns, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_and]
      intro hi hj
      exact hno.mpr (by
        have hi' : i = ⟨px.eval w.length + 1, by simp [controlRaw]⟩ := Fin.ext hi
        subst hi'
        have hj' : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj
        subst hj'
        exact hs) hLw
    · intro hR
      by_contra hLw
      have hp := hR.1 ⟨px.eval w.length + 1, by simp [controlRaw]⟩ ⟨0, by simp⟩ (hno.mp hLw)
      simp [sg, eraseSign] at hp
  refine ⟨controlRaw false (φ w), sg w, hGen w, hResp, ?_⟩
  have hcert : ∀ (i : Fin (controlRaw false (φ w)).q) (x : Transcript (controlRaw false (φ w)).q),
      CertifiedBefore (controlRaw false (φ w)).system x i.val := by
    intro i x j hj _
    refine ⟨fun _ => false, ?_⟩
    simp only [controlRaw, show j.val ≠ px.eval w.length + 1 by have := i.isLt; simp [controlRaw] at this; omega,
      ↓reduceDIte, BooleanCircuit.eval_constant]
  have hrv : RelativeValid (sg w).graph (controlRaw false (φ w)).system ↔
      Respects (sg w).graph (controlRaw false (φ w)).system := by
    constructor
    · intro hr i p r hle hp
      let x : Transcript (controlRaw false (φ w)).q := fun k => if hk : k.val < i.val then p ⟨k.val, hk⟩ else false
      let y : Transcript (controlRaw false (φ w)).q := fun k => if hk : k.val < i.val then r ⟨k.val, hk⟩ else false
      have hx : NPOracle.history x i = p := by funext k; dsimp only [NPOracle.history, x]; exact dite_eq_left k.isLt
      have hy : NPOracle.history y i = r := by funext k; dsimp only [NPOracle.history, y]; exact dite_eq_left k.isLt
      have hr' := hr i x y (hcert i x) (hcert i y)
      rw [hx, hy] at hr'
      exact hr' hle hp
    · intro hr i x y _ _ hle hp; exact hr i _ _ hle hp
  exact hResp.trans hrv.symm

theorem fullValid_piTwo_hard {L : List Bool → Prop} (hL : InPiTwo L) :
    ManyOneReduces L FullValid := by
  obtain ⟨G, hG⟩ := controlGraph_piTwo_hard hL
  refine ⟨G, fun w => ?_⟩
  obtain ⟨F, sg, hgw, hR, _⟩ := hG w
  rw [hgw, FullValid, decodeGraphInstance_encode]
  simpa using hR

end NPOracle.SemanticGraph
