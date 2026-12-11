import Theoretical.Games.GameComplexityG3Compile
import Theoretical.Machines.BitOracle.BitChecks
import Theoretical.Rank.EncodingConsumption

/-! Total `BitEmit` validation and evaluation of `UnboundedFormula`, `BooleanCircuit`,
`frameWords`, and `MinRankInstance` encodings (used by G4's `NEXP₂` verifier for
`MIN-RANK-HIGH` and `coNEXP₂` verifier for `MIN-RANK-LOW`). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding _root_.NPOracle.ActualRankEncoding RawSATBatch SATQueryCertificate BitEmit

/-! ### 1. Total `readUnary`, `readFrame`, and `readFrameWords` checks -/

theorem readUnary_eq_some_iff (w : List Bool) (n : Nat) (r : List Bool) :
    readUnary w = some (n, r) ↔ w = unary n ++ r := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [readUnary, unary]
    | cons b w => cases b <;> simp [readUnary, unary]
  | succ n ih =>
    cases w with
    | nil => simp [readUnary, unary]
    | cons b w =>
      cases b with
      | false => simp [readUnary, unary, List.replicate_succ]
      | true => simp [readUnary, unary, List.replicate_succ, ih]

theorem leadingOnes_lt_iff (w : List Bool) :
    leadingOnes w < w.length ↔ ∃ rest, readUnary w = some (leadingOnes w, rest) ∧
      rest = w.drop (leadingOnes w + 1) := by
  have hlo : ∀ u, leadingOnes u = (u.takeWhile id).length := by
    intro u; induction u with
    | nil => rfl
    | cons b u ih =>
      cases b with
      | false =>
        have : false :: u = unary 0 ++ u := rfl
        rw [this, leadingOnes, first_ones]; rfl
      | true =>
        simp only [List.takeWhile_cons, id_eq, ↓reduceIte, List.length_cons]
        have hstep : leadingOnes (true :: u) = leadingOnes u + 1 := by
          unfold leadingOnes BitStream.Table.apply indexOnes
          simp only [BitStream.Table.scan]
          clear ih
          induction u with
          | nil => rfl
          | cons c u ih =>
            cases c <;> simp [BitStream.Table.scan] at ih ⊢
        omega
  rw [hlo]
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
    cases b with
    | false => simp [readUnary]
    | true =>
      simp only [List.takeWhile_cons, id_eq, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right,
        readUnary, Option.map_eq_some_iff, List.drop_succ_cons]
      constructor
      · intro h
        obtain ⟨rest, hr, hre⟩ := ih.mp h
        exact ⟨rest, ⟨((w.takeWhile id).length, rest), hr, rfl⟩, hre⟩
      · rintro ⟨rest, ⟨⟨m, r'⟩, hr', heq⟩, _⟩
        injection heq with hm hr
        have hrm : (w.takeWhile id).length = m := Nat.succ.inj hm.symm
        subst hrm
        exact ih.mpr ⟨r', hr', by
          have hw := (readUnary_eq_some_iff _ _ _).mp hr'
          have htw : (List.takeWhile id (unary (w.takeWhile id).length ++ r')).length = (w.takeWhile id).length := by
            rw [← hlo, leadingOnes, first_ones]; simp
          rw [hw, htw]; exact (List.drop_left' (unary_length _)).symm⟩

theorem hasUnary_iff (w : List Bool) :
    leadingOnes w < w.length ↔ readUnary w = some (leadingOnes w, w.drop (leadingOnes w + 1)) := by
  have h := leadingOnes_lt_iff w
  constructor
  · intro hlt; obtain ⟨_, hr, rfl⟩ := h.mp hlt; exact hr
  · intro hr; exact h.mpr ⟨_, hr, rfl⟩

private theorem leadingOnes_le (w : List Bool) : leadingOnes w ≤ w.length := by
  have hgo : ∀ (s : Bool) (u : List Bool), (indexOnes.scan s u).length ≤ u.length := by
    intro s u; induction u generalizing s with
    | nil => simp [BitStream.Table.scan, indexOnes]
    | cons b u ih =>
      cases s <;> cases b <;> simp [BitStream.Table.scan, indexOnes] <;>
        exact (ih _).trans (by omega)
  simp only [leadingOnes, BitStream.Table.apply, Bool.false_eq_true, ↓reduceIte]
  exact hgo _ w

theorem leadingOnes_eq_of_readUnary {w : List Bool} {n : Nat} {r : List Bool}
    (h : readUnary w = some (n, r)) : leadingOnes w = n ∧ r = w.drop (n + 1) := by
  obtain rfl := (readUnary_eq_some_iff w n r).mp h
  exact ⟨by simp [leadingOnes, first_ones], by rw [List.drop_left' (unary_length n)]⟩

def validFrame (w : List Bool) : Bool :=
  let n := leadingOnes w
  decide (n + 1 + n ≤ w.length)

def frameHead (w : List Bool) : List Bool :=
  let n := leadingOnes w
  (w.drop (n + 1)).take n

def frameTail (w : List Bool) : List Bool :=
  let n := leadingOnes w
  w.drop (n + 1 + n)

theorem validFrame_iff (w : List Bool) :
    validFrame w = true ↔ readFrame w = some (frameHead w, frameTail w) := by
  unfold validFrame frameHead frameTail readFrame
  constructor
  · intro h
    simp only [decide_eq_true_eq] at h
    have hu := (hasUnary_iff w).mp (by omega)
    rw [hu]; simp only [bind, Option.bind_some, List.length_drop]
    simp [show leadingOnes w ≤ w.length - (leadingOnes w + 1) by omega, List.drop_drop]
  · intro h
    cases hu : readUnary w with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨m, r'⟩
      obtain ⟨hm, hr'⟩ := leadingOnes_eq_of_readUnary hu
      subst hr'
      simp only [hu, bind, Option.bind_some, List.length_drop] at h
      split at h
      · next hle =>
        have hlt : leadingOnes w < w.length := (hasUnary_iff w).mpr (by simpa [hm] using hu)
        simp only [decide_eq_true_eq]; omega
      · cases h

private def tableStep (st : List Bool) : List Bool :=
  match st with
  | [] => [false]
  | false :: _ => [false]
  | true :: bs =>
    let k := leadingOnes bs
    let rest := bs.drop (k + 1)
    if k = 0 then
      if rest.isEmpty then [true, false] else [false]
    else if validFrame rest then
      true :: unary (k - 1) ++ frameTail rest
    else [false]

private theorem tableStep_computes : Computes tableStep := by
  let s : List Bool → List Bool := id
  have hw := Writes.input s
  have hok := hw.bit (Counts.constant s 0)
  have hbs := hw.drop (Counts.constant s 1)
  have hk := hbs.ones
  have hrest := hbs.drop (hk.add (Counts.constant s 1))
  have hn := hrest.ones
  have hvf := ((hn.add (Counts.constant s 1)).add hn).le hrest.length
  have hft := hrest.drop ((hn.add (Counts.constant s 1)).add hn)
  have hzero := Writes.branch (hrest.length.equal (Counts.constant s 0))
    (Writes.fixed s [true, false]) (Writes.fixed s [false])
  have hsucc := Writes.branch hvf
    (((Writes.fixed s [true]).append (hk.sub (Counts.constant s 1)).unary).append hft)
    (Writes.fixed s [false])
  exact ((Writes.branch hok (Writes.branch (hk.equal (Counts.constant s 0)) hzero hsucc)
    (Writes.fixed s [false])).eq fun w => by
      cases w with
      | nil => rfl
      | cons b bs =>
        cases b with
        | false => rfl
        | true =>
          simp only [tableStep, s, id_eq, List.getElem?_cons_zero, Option.getD_some,
            List.drop_succ_cons, List.drop_zero, leadingOnes, validFrame, frameTail]
          by_cases h0 : (indexOnes.apply false bs).length = 0
          · cases bs with
            | nil => simp [h0]
            | cons c cs => cases cs <;> simp [h0]
          · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hv : (indexOnes.apply false (bs.drop ((indexOnes.apply false bs).length + 1))).length + 1 +
                (indexOnes.apply false (bs.drop ((indexOnes.apply false bs).length + 1))).length ≤
                (bs.drop ((indexOnes.apply false bs).length + 1)).length <;>
              simp).computes

private theorem tableStep_len_le (st : List Bool) :
    2 ≤ st.length ∨ st = [false] → (tableStep st).length ≤ st.length ∧
      (2 ≤ (tableStep st).length ∨ tableStep st = [false]) := by
  intro h; cases st with
  | nil => rcases h with h | h <;> simp at h
  | cons b bs =>
    cases b with
    | false => simp [tableStep]
    | true =>
      have hbs : 1 ≤ bs.length := by rcases h with h | h <;> simp at h; omega
      simp only [tableStep]
      by_cases h0 : leadingOnes bs = 0
      · simp only [h0, ↓reduceIte]
        cases bs.drop 1 <;> simp; omega
      · simp only [h0, ↓reduceIte]
        by_cases hvf : validFrame (bs.drop (leadingOnes bs + 1)) = true
        · simp only [hvf, ↓reduceIte, frameTail, List.length_cons, List.length_append, unary_length, List.length_drop]
          have hle := leadingOnes_le bs; omega
        · simp [hvf]

/-- Note: start `tableStep` from `true :: w` only when `leadingOnes w < w.length`, or pad with
`[true] ++ unary k ++ rest` where `bs.length ≥ 1`. Define `validFrameWordsBool` via `ValidTable`. -/
def readTableExact : Nat → List Bool → Option (List (List Bool))
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, bs => do
    let (hd, tl) ← readFrame bs
    let rest ← readTableExact k tl
    pure (hd :: rest)

theorem readTableExact_len {k : Nat} {bs : List Bool} {xs : List (List Bool)}
    (h : readTableExact k bs = some xs) : xs.length = k ∧ bs = table xs := by
  induction k generalizing bs xs with
  | zero =>
    cases bs with
    | nil => simp [readTableExact] at h; subst h; simp [table]
    | cons _ _ => simp [readTableExact] at h
  | succ k ih =>
    simp only [readTableExact, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨hd, tl⟩, hf, ys, hy, rfl⟩ := h
    obtain ⟨hlen, rfl⟩ := ih hy
    unfold readFrame at hf
    cases hu : readUnary bs with
    | none => simp [hu] at hf
    | some p =>
      rcases p with ⟨m, r'⟩
      obtain ⟨hm, hr'⟩ := leadingOnes_eq_of_readUnary hu
      subst hr'
      simp only [hu, bind, Option.bind_some] at hf
      split at hf
      · next hle =>
        injection hf with he; injection he with h1 h2; subst h1
        refine ⟨by simp [hlen], ?_⟩
        rw [table_cons, frame]
        have heq := (readUnary_eq_some_iff bs m (bs.drop (m + 1))).mp hu
        have hlen' : ((bs.drop (m + 1)).take m).length = m := by simp only [List.length_drop] at hle; simp; omega
        rw [hlen', ← h2, List.append_assoc, List.take_append_drop]
        exact heq
      · cases hf

theorem readFrameWords_eq_iff (w : List Bool) (xs : List (List Bool)) :
    readFrameWords w = some xs ↔
      leadingOnes w < w.length ∧ readTableExact (leadingOnes w) (w.drop (leadingOnes w + 1)) = some xs := by
  have hgo : ∀ k bs, readWordBlocks k bs = readTableExact k bs := by
    intro k; induction k with
    | zero => intro bs; cases bs <;> rfl
    | succ k ih =>
      intro bs; simp only [readWordBlocks, readTableExact, readFrame, bind]
      cases readUnary bs with
      | none => rfl
      | some p =>
        rcases p with ⟨len, tail⟩; simp only [Option.bind_some]
        by_cases hle : len ≤ tail.length <;> simp [hle, ih]
  unfold readFrameWords
  constructor
  · intro h
    cases hu : readUnary w with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨m, r'⟩
      obtain ⟨hm, hr'⟩ := leadingOnes_eq_of_readUnary hu
      subst hr'
      simp only [hu, bind, Option.bind_some, hgo] at h
      exact ⟨(hasUnary_iff w).mpr (by simpa [hm] using hu), by simpa [hm] using h⟩
  · rintro ⟨hlt, ht⟩
    rw [(hasUnary_iff w).mp hlt]; simp only [bind, Option.bind_some, hgo]; exact ht

private theorem tableStep_valid_iff (k : Nat) (bs : List Bool) (t : Nat) (ht : bs.length + 1 ≤ t) :
    tableStep^[t] (true :: unary k ++ bs) = [true, false] ↔
      (readTableExact k bs).isSome := by
  induction k generalizing bs t with
  | zero =>
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have h1 : tableStep (true :: unary 0 ++ []) = [true, false] := by
        change tableStep [true, false] = [true, false]
        have hlo0 : leadingOnes [false] = 0 := by
          have := congrArg List.length (first_ones 0 [])
          simpa [leadingOnes, unary] using this
        simp [tableStep, hlo0]
      rw [h1, Function.iterate_fixed (show tableStep [true, false] = [true, false] from h1)]
      simp [readTableExact]
    | cons b bs =>
      have h1 : tableStep (true :: unary 0 ++ (b :: bs)) = [false] := by
        have hlo : leadingOnes (false :: b :: bs) = 0 := by simp [leadingOnes, show false :: b :: bs = unary 0 ++ (b :: bs) from rfl, first_ones]
        simp [tableStep, unary, hlo]
      rw [h1, Function.iterate_fixed (show tableStep [false] = [false] from rfl)]
      simp [readTableExact]
  | succ k ih =>
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    have hlo : leadingOnes (unary (k + 1) ++ bs) = k + 1 := by simp [leadingOnes, first_ones]
    have hdr : (unary (k + 1) ++ bs).drop (k + 2) = bs := List.drop_left' (unary_length (k + 1))
    rw [Function.iterate_succ_apply]
    have hstep : tableStep (true :: unary (k + 1) ++ bs) =
        if validFrame bs then true :: unary k ++ frameTail bs else [false] := by
      simp [tableStep, hlo, hdr]
    rw [hstep]
    by_cases hvf : validFrame bs = true
    · simp only [hvf, ↓reduceIte]
      have hrf := (validFrame_iff bs).mp hvf
      have hlt : (frameTail bs).length + 1 ≤ t' := by
        simp only [validFrame, decide_eq_true_eq] at hvf
        simp only [frameTail, List.length_drop]; omega
      rw [ih (frameTail bs) t' hlt]
      simp only [readTableExact, hrf, bind, Option.bind_some]
      cases readTableExact k (frameTail bs) <;> simp
    · simp only [hvf, Bool.false_eq_true, ↓reduceIte, Function.iterate_fixed (show tableStep [false] = [false] from rfl)]
      cases hrf : readFrame bs with
      | none => simp [readTableExact, hrf, bind]
      | some p =>
        obtain ⟨h1, h2⟩ : p.1 = frameHead bs ∧ p.2 = frameTail bs := by
          unfold readFrame at hrf
          cases hu : readUnary bs with
          | none => simp [hu] at hrf
          | some q =>
            rcases q with ⟨m, r'⟩
            obtain ⟨hm, hr'⟩ := leadingOnes_eq_of_readUnary hu
            subst hr'
            simp only [hu, bind, Option.bind_some] at hrf
            split at hrf <;> [ (injection hrf with he; subst he; exact ⟨by simp [frameHead, hm], by simp [frameTail, hm, List.drop_drop]⟩); cases hrf ]
        rw [show p = (frameHead bs, frameTail bs) from Prod.ext h1 h2] at hrf
        exact absurd ((validFrame_iff bs).mpr hrf) hvf

theorem validTable_tests {A : Type} {s : A → List Bool} {k : A → Nat} {bs : A → List Bool}
    (hk : Counts s k) (hbs : Writes s bs) :
    Tests s fun a => (readTableExact (k a) (bs a)).isSome := by
  let v (a : A) (i : Nat) := tableStep^[i] (true :: unary (k a) ++ bs a)
  have hinv : ∀ a i, (v a (i + 1)).length ≤ (v a i).length ∧ (2 ≤ (v a i).length ∨ v a i = [false]) := by
    intro a i; induction i with
    | zero =>
      have h0 : 2 ≤ (v a 0).length ∨ v a 0 = [false] := Or.inl (by simp [v, unary_length]; omega)
      exact ⟨(tableStep_len_le _ h0).1, h0⟩
    | succ i ih =>
      have h1 : 2 ≤ (v a (i + 1)).length ∨ v a (i + 1) = [false] := by
        rw [show v a (i + 1) = tableStep (v a i) from Function.iterate_succ_apply' ..]
        exact (tableStep_len_le _ ih.2).2
      rw [show v a (i + 2) = tableStep (v a (i + 1)) from Function.iterate_succ_apply' ..]
      exact ⟨(tableStep_len_le _ h1).1, h1⟩
  have hiter := Writes.iterate (hbs.length.add (Counts.constant s 1)) v
    (((Writes.fixed s [true]).append hk.unary).append hbs |>.eq fun _ => rfl)
    ((Writes.input (fun z : Rows (fun a => (bs a).length + 1) => v z.1 z.2.val)).map tableStep_computes
      |>.eq fun z => (Function.iterate_succ_apply' tableStep z.2.val _).symm)
    (fun a i _ => (hinv a i).1)
  exact (Writes.equalWord hiter (Writes.fixed s [true, false])).same fun a =>
    Bool.eq_iff_iff.mpr <| by
      simp only [decide_eq_true_eq]
      exact tableStep_valid_iff (k a) (bs a) ((bs a).length + 1) le_rfl

/-! ### 2. Total `BooleanCircuit` validation and evaluation -/

/-- Validate one formula token in `okBit :: unary pending ++ rem` with wire indices `< limit`. -/
def validGateStep (limit : Nat) (st : List Bool) : List Bool :=
  match st with
  | true :: bs =>
    let p := leadingOnes bs
    if p + 1 ≤ bs.length then
      let rem := bs.drop (p + 1)
      if p = 0 then true :: bs
      else if 3 ≤ rem.length then
        let b0 := rem[0]?.getD false
        let b1 := rem[1]?.getD false
        let b2 := rem[2]?.getD false
        if !b0 && !b1 then true :: unary (p - 1) ++ rem.drop 3
        else if !b0 && b1 then
          if !b2 then
            let k := leadingOnes (rem.drop 3)
            if 4 + k ≤ rem.length && decide (k < limit) then
              true :: unary (p - 1) ++ rem.drop (4 + k)
            else [false]
          else true :: unary p ++ rem.drop 3
        else if b0 && !b1 then
          let k := leadingOnes (rem.drop 3)
          if 4 + k ≤ rem.length then
            true :: unary (p - 1 + k) ++ rem.drop (4 + k)
          else [false]
        else [false]
      else [false]
    else [false]
  | _ => [false]

theorem validGateStep_len_le (limit : Nat) (st : List Bool) (hne : st ≠ []) :
    (validGateStep limit st).length ≤ st.length := by
  cases st with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    cases b with
    | false => simp [validGateStep]
    | true =>
      simp only [validGateStep]
      split
      · next hlen =>
        split
        · exact le_rfl
        · split
          · split
            · simp [unary_length]; omega
            · split
              · split
                · split
                  · next hc => simp at hc; simp [unary_length]; omega
                  · simp
                · simp [unary_length]; omega
              · split
                · split
                  · next hc => simp at hc; simp [unary_length]; omega
                  · simp
                · simp
          · simp
      · simp

def tokenIsTag0 : BitStream.Table :=
  ⟨TokState, inferInstance, .tag0, fun s b => (tokStep s b, some (decide (s == .tag0))), fun _ => none⟩

/-- Process position `pos` (scanning right-to-left) of a valid `encodeFormula` on wire values `wires`. -/
def evalTokenAt (code tags wires : List Bool) (pos : Nat) (stk : List Bool) : List Bool :=
  if !(tags[pos]?.getD false) then stk
  else
    let b0 := code[pos]?.getD false
    let b1 := code[pos + 1]?.getD false
    let b2 := code[pos + 2]?.getD false
    if !b0 && !b1 then b2 :: stk
    else if !b0 && b1 then
      if !b2 then
        let k := leadingOnes (code.drop (pos + 3))
        (wires[k]?.getD false) :: stk
      else (!(stk[0]?.getD false)) :: stk.drop 1
    else if b0 && !b1 then
      let k := leadingOnes (code.drop (pos + 3))
      let res := if !b2 then (stk.take k).all id else (stk.take k).any id
      res :: stk.drop k
    else stk

def evalFormulaRTL (code wires : List Bool) : List Bool :=
  let tags := tokenIsTag0.apply false code
  (List.range code.length).foldl (fun stk t => evalTokenAt code tags wires (code.length - 1 - t) stk) []

/-! ### 3. `validGateStep` exactness and `BitEmit` computability -/

def ValidFormulas (limit : Nat) : Nat → List Bool → Prop
  | 0, bs => bs = []
  | p + 1, bs => ∃ (f : UnboundedFormula (Fin limit)) (rest : List Bool),
      bs = encodeFormula f ++ rest ∧ ValidFormulas limit p rest

private theorem validFormulas_append {limit p q : Nat} {a b : List Bool}
    (ha : ValidFormulas limit p a) (hb : ValidFormulas limit q b) :
    ValidFormulas limit (p + q) (a ++ b) := by
  induction p generalizing a with
  | zero => subst ha; simpa using hb
  | succ p ih =>
    obtain ⟨f, rest, rfl, hr⟩ := ha
    rw [Nat.succ_add, List.append_assoc]
    exact ⟨f, rest ++ b, rfl, ih hr⟩

private theorem validFormulas_split {limit p q : Nat} {bs : List Bool}
    (h : ValidFormulas limit (p + q) bs) :
    ∃ a b, bs = a ++ b ∧ ValidFormulas limit p a ∧ ValidFormulas limit q b := by
  induction p generalizing bs with
  | zero => exact ⟨[], bs, rfl, rfl, by simpa using h⟩
  | succ p ih =>
    rw [Nat.succ_add] at h
    obtain ⟨f, rest, rfl, hr⟩ := h
    obtain ⟨a, b, rfl, ha, hb⟩ := ih hr
    exact ⟨encodeFormula f ++ a, b, (List.append_assoc ..).symm, ⟨f, a, rfl, ha⟩, hb⟩

theorem validFormulas_iff_fn {limit k : Nat} {bs : List Bool} :
    ValidFormulas limit k bs ↔ ∃ fs : Fin k → UnboundedFormula (Fin limit),
      bs = (List.finRange k).flatMap fun i => encodeFormula (fs i) := by
  induction k generalizing bs with
  | zero =>
    constructor
    · intro h; exact ⟨Fin.elim0, by simpa [ValidFormulas] using h⟩
    · rintro ⟨_, rfl⟩; rfl
  | succ k ih =>
    constructor
    · rintro ⟨f, rest, rfl, hr⟩
      obtain ⟨fs, rfl⟩ := ih.mp hr
      exact ⟨Fin.cons f fs, by simp [List.finRange_succ, List.flatMap_map]⟩
    · rintro ⟨fs, rfl⟩
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      exact ⟨fs 0, _, rfl, ih.mpr ⟨fun i => fs i.succ, rfl⟩⟩

theorem validGateStep_iff (limit : Nat) (p : Nat) (rem suf : List Bool) (t : Nat)
    (ht : rem.length ≤ t) :
    (validGateStep limit)^[t] (true :: unary p ++ rem) = true :: false :: suf ↔
      ∃ pref, rem = pref ++ suf ∧ ValidFormulas limit p pref := by
  have hfixF : ∀ n, (validGateStep limit)^[n] [false] = [false] := fun n => Function.iterate_fixed rfl n
  have hlo : ∀ m u, leadingOnes (unary m ++ u) = m ∧ (unary m ++ u).drop (m + 1) = u := fun m u =>
    ⟨by simp [leadingOnes, first_ones], List.drop_left' (unary_length m)⟩
  have hlen : ∀ m u, m + 1 ≤ (unary m ++ u).length := fun m u => by simp [unary_length]
  induction t generalizing p rem with
  | zero =>
    obtain rfl : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases p with
    | zero =>
      simp only [Function.iterate_zero_apply, unary, List.replicate_zero, List.nil_append, List.append_nil,
        List.cons.injEq, true_and, ValidFormulas, exists_eq_right]
    | succ p =>
      simp only [Function.iterate_zero_apply, unary, List.replicate_succ, List.cons_append, List.append_nil,
        List.cons.injEq, Bool.true_eq_false, false_and, true_and, false_iff, not_exists, not_and]
      intro pref hnil; obtain rfl : pref = [] := (List.append_eq_nil_iff.mp hnil.symm).1
      rintro ⟨f, rest, hf, _⟩; cases f <;> simp [encodeFormula] at hf
  | succ t ih =>
    cases p with
    | zero =>
      have hfix0 : validGateStep limit (true :: unary 0 ++ rem) = true :: unary 0 ++ rem := by
        have hlo0 : leadingOnes (false :: rem) = 0 := (hlo 0 rem).1
        simp [validGateStep, unary, hlo0]
      rw [Function.iterate_fixed hfix0]
      simp only [unary, List.replicate_zero, List.nil_append, List.cons_append, List.cons.injEq, true_and, ValidFormulas]
      exact ⟨fun h => ⟨[], h, rfl⟩, fun ⟨_, h, hp⟩ => by simpa [hp] using h⟩
    | succ p =>
      rw [Function.iterate_succ_apply]
      have hstep : validGateStep limit (true :: unary (p + 1) ++ rem) =
          if 3 ≤ rem.length then
            let b0 := rem[0]?.getD false; let b1 := rem[1]?.getD false; let b2 := rem[2]?.getD false
            if !b0 && !b1 then true :: unary p ++ rem.drop 3
            else if !b0 && b1 then
              if !b2 then
                let k := leadingOnes (rem.drop 3)
                if 4 + k ≤ rem.length && decide (k < limit) then true :: unary p ++ rem.drop (4 + k) else [false]
              else true :: unary (p + 1) ++ rem.drop 3
            else if b0 && !b1 then
              let k := leadingOnes (rem.drop 3)
              if 4 + k ≤ rem.length then true :: unary (p + k) ++ rem.drop (4 + k) else [false]
            else [false]
          else [false] := by
        have hvs : ∀ bs, validGateStep limit (true :: bs) =
            let p := leadingOnes bs
            if p + 1 ≤ bs.length then
              let rem := bs.drop (p + 1)
              if p = 0 then true :: bs
              else if 3 ≤ rem.length then
                let b0 := rem[0]?.getD false; let b1 := rem[1]?.getD false; let b2 := rem[2]?.getD false
                if !b0 && !b1 then true :: unary (p - 1) ++ rem.drop 3
                else if !b0 && b1 then
                  if !b2 then
                    let k := leadingOnes (rem.drop 3)
                    if 4 + k ≤ rem.length && decide (k < limit) then true :: unary (p - 1) ++ rem.drop (4 + k) else [false]
                  else true :: unary p ++ rem.drop 3
                else if b0 && !b1 then
                  let k := leadingOnes (rem.drop 3)
                  if 4 + k ≤ rem.length then true :: unary (p - 1 + k) ++ rem.drop (4 + k) else [false]
                else [false]
              else [false]
            else [false] := fun _ => rfl
        rw [List.cons_append, hvs]; dsimp only
        rw [(hlo (p + 1) rem).1, (hlo (p + 1) rem).2, ite_eq_left (hlen (p + 1) rem), ite_eq_right (Nat.succ_ne_zero p), Nat.add_sub_cancel]
      rw [hstep]
      match rem with
      | [] | [_] | [_, _] =>
        simp only [List.length_nil, List.length_cons, Nat.not_le.mpr (by decide : 0 < 3),
          Nat.not_le.mpr (by decide : 0 + 1 < 3), Nat.not_le.mpr (by decide : 0 + 1 + 1 < 3),
          ↓reduceIte, hfixF, List.cons.injEq, Bool.false_eq_true, false_and, false_iff, not_exists, not_and]
        rintro pref hpre ⟨f, rest, rfl, _⟩; cases f <;> simp [encodeFormula] at hpre
      | false :: false :: b :: rest =>
        simp only [List.length_cons, show 3 ≤ rest.length + 1 + 1 + 1 by omega, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Bool.not_false,
          Bool.and_self, List.drop_succ_cons, List.drop_zero]
        have hih := ih p rest (by simp at ht; omega)
        refine hih.trans ?_
        constructor
        · rintro ⟨pref, rfl, hp⟩
          exact ⟨encodeFormula (.literal b) ++ pref, rfl, ⟨.literal b, pref, rfl, hp⟩⟩
        · rintro ⟨pref, heq, ⟨f, r', rfl, hp⟩⟩
          cases f with
          | literal b' =>
            simp only [encodeFormula, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
            obtain ⟨rfl, hr'⟩ := heq; exact ⟨r', hr', hp⟩
          | _ => simp [encodeFormula] at heq
      | false :: true :: true :: rest =>
        simp only [List.length_cons, show 3 ≤ rest.length + 1 + 1 + 1 by omega, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Bool.not_false,
          Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, List.drop_succ_cons, List.drop_zero]
        have hih := ih (p + 1) rest (by simp at ht; omega)
        refine hih.trans ?_
        constructor
        · rintro ⟨pref, rfl, ⟨f, r', rfl, hp⟩⟩
          exact ⟨encodeFormula (.neg f) ++ r', rfl, ⟨.neg f, r', rfl, hp⟩⟩
        · rintro ⟨pref, heq, ⟨f, r', rfl, hp⟩⟩
          cases f with
          | neg g =>
            simp only [encodeFormula, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
            exact ⟨encodeFormula g ++ r', heq, ⟨g, r', rfl, hp⟩⟩
          | _ => simp [encodeFormula] at heq
      | false :: true :: false :: rest =>
        simp only [List.length_cons, show 3 ≤ rest.length + 1 + 1 + 1 by omega, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Bool.not_false,
          Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, List.drop_succ_cons, List.drop_zero]
        set k := leadingOnes rest
        by_cases hc : k < rest.length ∧ k < limit
        · have hcb : (decide (4 + k ≤ rest.length + 1 + 1 + 1) && decide (k < limit)) = true := by simp; omega
          simp only [hcb, ↓reduceIte]
          have hu := (readUnary_eq_some_iff rest k (rest.drop (k + 1))).mp ((hasUnary_iff rest).mp hc.1)
          have hdr : (false :: true :: false :: rest).drop (4 + k) = rest.drop (k + 1) := by
            rw [show 4 + k = k + 1 + 1 + 1 + 1 by omega]; simp only [List.drop_succ_cons]
          have hih := ih p (rest.drop (k + 1)) (by simp at ht ⊢; omega)
          rw [hdr]
          refine hih.trans ?_
          constructor
          · rintro ⟨pref, heq, hp⟩
            exact ⟨encodeFormula (.input ⟨k, hc.2⟩) ++ pref, by
              simp only [encodeFormula, List.cons_append, List.nil_append, List.append_assoc]; rw [← heq, ← hu],
              ⟨.input ⟨k, hc.2⟩, pref, rfl, hp⟩⟩
          · rintro ⟨pref, heq, ⟨f, r', rfl, hp⟩⟩
            cases f with
            | input i =>
              simp only [encodeFormula, List.cons_append, List.nil_append, List.cons.injEq, true_and, List.append_assoc] at heq
              have hki : k = i.val := by change leadingOnes rest = i.val; rw [heq]; exact (hlo i.val _).1
              have hre : rest.drop (k + 1) = r' ++ suf := by rw [heq, hki]; exact (hlo i.val _).2
              exact ⟨r', hre, hp⟩
            | _ => simp [encodeFormula] at heq
        · have hcb : (decide (4 + k ≤ rest.length + 1 + 1 + 1) && decide (k < limit)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hcb, Bool.false_eq_true, ↓reduceIte, hfixF, List.cons.injEq, Bool.false_eq_true, false_and,
            false_iff, not_exists, not_and]
          rintro pref heq ⟨f, r', rfl, _⟩
          cases f with
          | input i =>
            simp only [encodeFormula, List.cons_append, List.nil_append, List.cons.injEq, true_and, List.append_assoc] at heq
            have hki : k = i.val := by change leadingOnes rest = i.val; rw [heq]; exact (hlo i.val _).1
            have hlt : k < rest.length := by rw [hki, heq]; simp [unary_length]; omega
            exact hc ⟨hlt, hki ▸ i.isLt⟩
          | _ => simp [encodeFormula] at heq
      | true :: false :: d :: rest =>
        simp only [List.length_cons, show 3 ≤ rest.length + 1 + 1 + 1 by omega, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Bool.not_false,
          Bool.not_true, Bool.and_true, Bool.and_self, Bool.false_eq_true, List.drop_succ_cons, List.drop_zero]
        set k := leadingOnes rest
        by_cases hk : k < rest.length
        · have hcb : 4 + k ≤ rest.length + 1 + 1 + 1 := by omega
          simp only [hcb, ↓reduceIte]
          have hu := (readUnary_eq_some_iff rest k (rest.drop (k + 1))).mp ((hasUnary_iff rest).mp hk)
          have hdr : (true :: false :: d :: rest).drop (4 + k) = rest.drop (k + 1) := by
            rw [show 4 + k = k + 1 + 1 + 1 + 1 by omega]; simp only [List.drop_succ_cons]
          have hih := ih (p + k) (rest.drop (k + 1)) (by simp at ht ⊢; omega)
          rw [hdr]
          refine hih.trans ?_
          constructor
          · rintro ⟨pref, heq, hp⟩
            obtain ⟨a, b, rfl, ha, hb⟩ := validFormulas_split (Nat.add_comm p k ▸ hp)
            obtain ⟨args, rfl⟩ := validFormulas_iff_fn.mp ha
            let g : UnboundedFormula (Fin limit) := if d then .any args else .all args
            refine ⟨encodeFormula g ++ b, ?_, ⟨g, b, rfl, hb⟩⟩
            have hge : encodeFormula g = [true, false, d] ++ unary k ++ (List.finRange k).flatMap (fun i => encodeFormula (args i)) := by
              cases d <;> rfl
            simp only [hge, List.cons_append, List.nil_append, List.append_assoc]
            rw [← List.append_assoc _ b suf, ← heq, ← hu]
          · rintro ⟨pref, heq, ⟨f, r', rfl, hp⟩⟩
            cases f with
            | @all k' args =>
              simp only [encodeFormula, List.cons_append, List.nil_append, List.cons.injEq, true_and, List.append_assoc] at heq
              obtain ⟨_, hrest⟩ := heq
              have hki : k = k' := by change leadingOnes rest = k'; rw [hrest]; exact (hlo k' _).1
              subst hki
              have hre : rest.drop (k + 1) = (List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ (r' ++ suf) := by
                rw [hrest]; exact (hlo k _).2
              exact ⟨_, by simpa [List.append_assoc] using hre,
                Nat.add_comm k p ▸ validFormulas_append (validFormulas_iff_fn.mpr ⟨args, rfl⟩) hp⟩
            | @any k' args =>
              simp only [encodeFormula, List.cons_append, List.nil_append, List.cons.injEq, true_and, List.append_assoc] at heq
              obtain ⟨_, hrest⟩ := heq
              have hki : k = k' := by change leadingOnes rest = k'; rw [hrest]; exact (hlo k' _).1
              subst hki
              have hre : rest.drop (k + 1) = (List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ (r' ++ suf) := by
                rw [hrest]; exact (hlo k _).2
              exact ⟨_, by simpa [List.append_assoc] using hre,
                Nat.add_comm k p ▸ validFormulas_append (validFormulas_iff_fn.mpr ⟨args, rfl⟩) hp⟩
            | _ => simp [encodeFormula] at heq
        · simp only [show ¬ 4 + k ≤ rest.length + 1 + 1 + 1 by omega, ↓reduceIte, hfixF,
            List.cons.injEq, Bool.false_eq_true, false_and, false_iff, not_exists, not_and]
          rintro pref heq ⟨f, r', rfl, _⟩
          cases f with
          | @all k' args | @any k' args =>
            simp only [encodeFormula, List.cons_append, List.nil_append, List.cons.injEq, true_and, List.append_assoc] at heq
            have hki : k = k' := by change leadingOnes rest = k'; rw [heq.2]; exact (hlo k' _).1
            exact hk (by rw [hki, heq.2]; simp [unary_length]; omega)
          | _ => simp [encodeFormula] at heq
      | true :: true :: _ :: rest =>
        simp only [List.length_cons, show 3 ≤ rest.length + 1 + 1 + 1 by omega, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Bool.not_true,
          Bool.and_false, Bool.and_true, Bool.false_eq_true,
          hfixF, List.cons.injEq, false_and, false_iff, not_exists, not_and]
        rintro pref heq ⟨f, r', rfl, _⟩; cases f <;> simp [encodeFormula] at heq

private theorem validGateStep_computes :
    Writes (fun p : Nat × List Bool => unary p.1 ++ p.2) (fun p => validGateStep p.1 p.2) := by
  let s (p : Nat × List Bool) := unary p.1 ++ p.2
  obtain ⟨hlim, hst⟩ := Writes.splitUnary (s := s) (n := Prod.fst) (w := Prod.snd) (Writes.input s)
  have hok := hst.bit (Counts.constant s 0)
  have hbs := hst.drop (Counts.constant s 1)
  have hp := hbs.ones
  have hrem := hbs.drop (hp.add (Counts.constant s 1))
  have hb0 := hrem.bit (Counts.constant s 0)
  have hb1 := hrem.bit (Counts.constant s 1)
  have hb2 := hrem.bit (Counts.constant s 2)
  have hk := (hrem.drop (Counts.constant s 3)).ones
  have hbad := Writes.fixed s [false]
  have hlit := ((Writes.fixed s [true]).append (hp.sub (Counts.constant s 1)).unary).append (hrem.drop (Counts.constant s 3))
  have hinp := Writes.branch (((Counts.constant s 4).add hk).le hrem.length |>.and (hk.lt hlim))
    (((Writes.fixed s [true]).append (hp.sub (Counts.constant s 1)).unary).append (hrem.drop ((Counts.constant s 4).add hk))) hbad
  have hneg := ((Writes.fixed s [true]).append hp.unary).append (hrem.drop (Counts.constant s 3))
  have hagg := Writes.branch (((Counts.constant s 4).add hk).le hrem.length)
    (((Writes.fixed s [true]).append ((hp.sub (Counts.constant s 1)).add hk).unary).append (hrem.drop ((Counts.constant s 4).add hk))) hbad
  have body := Writes.branch (hb0.not.and hb1.not) hlit
    (Writes.branch (hb0.not.and hb1) (Writes.branch hb2.not hinp hneg)
      (Writes.branch (hb0.and hb1.not) hagg hbad))
  have inner := Writes.branch ((hp.add (Counts.constant s 1)).le hbs.length)
    (Writes.branch (hp.equal (Counts.constant s 0)) ((Writes.fixed s [true]).append hbs)
      (Writes.branch ((Counts.constant s 3).le hrem.length) body hbad)) hbad
  exact (Writes.branch hok inner hbad).eq fun ⟨lim, st⟩ => by
    cases st with
    | nil => rfl
    | cons b bs =>
      cases b with
      | false => rfl
      | true =>
        simp only [validGateStep, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero, leadingOnes]
        by_cases h1 : (indexOnes.apply false bs).length + 1 ≤ bs.length
        · simp only [h1, decide_true, ↓reduceIte]
          by_cases h2 : (indexOnes.apply false bs).length = 0
          · simp [h2]
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : 3 ≤ (bs.drop ((indexOnes.apply false bs).length + 1)).length
            · simp only [h3, decide_true, ↓reduceIte]
              set rem := bs.drop ((indexOnes.apply false bs).length + 1)
              rcases Bool.eq_false_or_eq_true (rem[0]?.getD false) with h0 | h0 <;>
                rcases Bool.eq_false_or_eq_true (rem[1]?.getD false) with h1' | h1' <;>
                rcases Bool.eq_false_or_eq_true (rem[2]?.getD false) with h2' | h2' <;>
                simp
            · simp
        · simp [h1]

def runValidGate (limit : Nat) (rem : List Bool) : List Bool :=
  (validGateStep limit)^[rem.length] (true :: unary 1 ++ rem)

theorem runValidGate_writes {A : Type} {s : A → List Bool} {lim : A → Nat} {rem : A → List Bool}
    (hlim : Counts s lim) (hrem : Writes s rem) :
    Writes s fun a => runValidGate (lim a) (rem a) := by
  let v (a : A) (i : Nat) := unary (lim a) ++ (validGateStep (lim a))^[i] (true :: unary 1 ++ rem a)
  have hne : ∀ a i, (validGateStep (lim a))^[i] (true :: unary 1 ++ rem a) ≠ [] := by
    intro a i; induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      cases h : (validGateStep (lim a))^[i] (true :: unary 1 ++ rem a) with
      | nil => exact (ih h).elim
      | cons b bs =>
        cases b with
        | false => simp [validGateStep]
        | true => dsimp only [validGateStep]; split_ifs <;> simp
  have hiter := Writes.iterate hrem.length v
    (hlim.unary.append ((Writes.fixed s [true, true, false]).append hrem) |>.eq fun _ => by simp [v, unary])
    (by
      let u := fun z : Rows (fun a => (rem a).length) => v z.1 z.2.val
      obtain ⟨ul, us⟩ := Writes.splitUnary (s := u) (n := fun z => lim z.1)
        (w := fun z => (validGateStep (lim z.1))^[z.2.val] (true :: unary 1 ++ rem z.1)) (Writes.input u)
      exact (ul.unary.append (validGateStep_computes.pull (fun z => (lim z.1, (validGateStep (lim z.1))^[z.2.val] (true :: unary 1 ++ rem z.1))) (Writes.input u))).eq fun z => by
        simp only [v, Function.iterate_succ_apply'])
    (fun a i _ => by
      simp only [v, List.length_append, Nat.add_le_add_iff_left, Function.iterate_succ_apply']
      exact validGateStep_len_le _ _ (hne a i))
  exact (Writes.splitUnary (s := s) (n := lim) (w := fun a => runValidGate (lim a) (rem a)) hiter).2

def validCircuitTail (n : Nat) : Nat → List Bool → List Bool
  | 0, rem => true :: rem
  | gc + 1, rem =>
    match runValidGate n rem with
    | true :: false :: suf => validCircuitTail (n + 1) gc suf
    | _ => [false]

private theorem encodeFormula_cast {a b : Nat} (e : a = b) (f : UnboundedFormula (Fin a)) :
    encodeFormula (cast (congrArg (fun t => UnboundedFormula (Fin t)) e) f) = encodeFormula f := by
  subst e; rfl

theorem validCircuitTail_iff (n gc : Nat) (rem : List Bool) :
    validCircuitTail n gc rem = [true] ↔
      ∃ gs : (i : Fin gc) → UnboundedFormula (Fin (n + i.val)),
        rem = encodeFields fun i => encodeFormula (gs i) := by
  induction gc generalizing n rem with
  | zero =>
    simp only [validCircuitTail, List.cons.injEq, true_and, encodeFields, List.finRange_zero, List.flatMap_nil]
    exact ⟨fun h => ⟨fun i => i.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ gc ih =>
    have hfail : ∀ (gs : (i : Fin (gc + 1)) → UnboundedFormula (Fin (n + i.val))),
        rem = encodeFields (fun i => encodeFormula (gs i)) →
        runValidGate n rem = true :: false :: encodeFields fun i : Fin gc => encodeFormula (gs i.succ) := fun gs hrem =>
      (validGateStep_iff n 1 rem (encodeFields fun i : Fin gc => encodeFormula (gs i.succ)) rem.length le_rfl).mpr
        ⟨encodeFormula (gs 0), by simpa [encodeFields, List.finRange_succ, List.flatMap_map, List.append_assoc] using hrem,
          ⟨cast (congrArg (fun t => UnboundedFormula (Fin t)) (Nat.add_zero n)) (gs 0), [],
            by rw [List.append_nil]; exact (encodeFormula_cast (Nat.add_zero n) (gs 0)).symm, rfl⟩⟩
    simp only [validCircuitTail]
    cases hrun : runValidGate n rem with
    | nil => exact ⟨fun h => (by cases h), fun ⟨gs, hr⟩ => (by rw [hfail gs hr] at hrun; cases hrun)⟩
    | cons b bs =>
      cases b with
      | false => exact ⟨fun h => (by cases h), fun ⟨gs, hr⟩ => (by rw [hfail gs hr] at hrun; cases hrun)⟩
      | true =>
        cases bs with
        | nil => exact ⟨fun h => (by cases h), fun ⟨gs, hr⟩ => (by rw [hfail gs hr] at hrun; cases hrun)⟩
        | cons c suf =>
          cases c with
          | true => exact ⟨fun h => (by cases h), fun ⟨gs, hr⟩ => (by rw [hfail gs hr] at hrun; cases hrun)⟩
          | false =>
            dsimp only
            obtain ⟨pref, hrem, ⟨f0, r0, rfl, hr0⟩⟩ := (validGateStep_iff n 1 rem suf rem.length le_rfl).mp hrun
            obtain rfl : r0 = [] := hr0
            rw [List.append_nil] at hrem; subst hrem
            rw [ih (n + 1) suf]
            constructor
            · rintro ⟨gs, rfl⟩
              refine ⟨fun i => Fin.cases (motive := fun j : Fin (gc + 1) => UnboundedFormula (Fin (n + j.val))) f0
                (fun j => cast (congrArg (fun t => UnboundedFormula (Fin t)) (by simp; omega)) (gs j)) i, ?_⟩
              simp only [encodeFields, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
              congr 1; apply List.flatMap_congr; intro j _
              exact (encodeFormula_cast (by simp; omega) (gs j)).symm
            · rintro ⟨gs, heq⟩
              have hsame := hfail gs heq
              rw [hrun] at hsame
              injection hsame with _ hs2; injection hs2 with _ hsuf
              subst hsuf
              refine ⟨fun j => cast (congrArg (fun t => UnboundedFormula (Fin t)) (by simp; omega)) (gs j.succ), ?_⟩
              unfold encodeFields; apply List.flatMap_congr; intro j _
              exact (encodeFormula_cast (by simp; omega) (gs j.succ)).symm

theorem validCircuit_checks {A : Type} {s : A → List Bool} {n : A → Nat} {code : A → List Bool}
    (hn : Counts s n) (hc : Writes s code) :
    Checks s fun a => ∃ C : BooleanCircuit (n a), readCircuit (n a) (code a) = some (C, []) := by
  have h1 := hc.ones.lt hc.length
  have hr1 := hc.drop (hc.ones.add (Counts.constant s 1))
  have h2 := hr1.ones.lt hr1.length
  have hgc := hc.ones
  have hout := hr1.ones
  have hgates := hr1.drop (hout.add (Counts.constant s 1))
  let stepFn (p : Nat × List Bool) : List Bool :=
    match p.2 with
    | true :: rem =>
      match runValidGate p.1 rem with
      | true :: false :: suf => true :: suf
      | _ => [false]
    | _ => [false]
  let v (a : A) (i : Nat) : List Bool :=
    validCircuitTail (n a) i ((code a).drop (leadingOnes (code a) + 1 + (leadingOnes ((code a).drop (leadingOnes (code a) + 1)) + 1)))
  -- Use `Writes.boundedSteps` carrying `okBit :: rem` (bounded by `1 + gates.length`).
  let gatesOf (a : A) := ((code a).drop (leadingOnes (code a) + 1)).drop (leadingOnes ((code a).drop (leadingOnes (code a) + 1)) + 1)
  have hstepSpec : ∀ m i rem,
      stepFn (m + i, validCircuitTail m i rem) = validCircuitTail m (i + 1) rem := by
    intro m i; induction i generalizing m with
    | zero => intro rem; rfl
    | succ i ih =>
      intro rem; simp only [validCircuitTail]
      cases runValidGate m rem with
      | nil => rfl
      | cons b bs =>
        cases b with
        | false => rfl
        | true =>
          cases bs with
          | nil => rfl
          | cons c suf =>
            cases c with
            | true => rfl
            | false => dsimp only; rw [show m + (i + 1) = m + 1 + i by omega]; exact ih (m + 1) suf
  have hstepLen : ∀ lim st, (stepFn (lim, st)).length ≤ max 1 st.length := by
    intro lim st; cases st with
    | nil => simp [stepFn]
    | cons b rem =>
      cases b with
      | false => simp [stepFn]
      | true =>
        simp only [stepFn]
        cases hr : runValidGate lim rem with
        | nil => simp
        | cons x xs =>
          cases x with
          | false => simp
          | true =>
            cases xs with
            | nil => simp
            | cons y suf =>
              cases y with
              | true => simp
              | false =>
                obtain ⟨pref, rfl, _⟩ := (validGateStep_iff lim 1 rem suf rem.length le_rfl).mp hr
                simp
  have hvBound : ∀ a i, i ≤ leadingOnes (code a) → (validCircuitTail (n a) i (gatesOf a)).length ≤ 1 + (gatesOf a).length := by
    intro a i _; induction i with
    | zero => simp [validCircuitTail]
    | succ i ih => rw [← hstepSpec]; exact (hstepLen _ _).trans (by omega)
  have hwalk := Writes.boundedSteps hgc ((Counts.constant s 1).add hgates.length)
    (fun a i => validCircuitTail (n a) i (gatesOf a))
    ((Writes.fixed s [true]).append hgates |>.eq fun _ => rfl)
    (fun u src idx cur => by
      let un := hn.pull Sigma.fst src
      have hok := cur.bit (Counts.constant u 0)
      have hrem := cur.drop (Counts.constant u 1)
      have hrun := runValidGate_writes (un.add idx) hrem
      have hr0 := hrun.bit (Counts.constant u 0)
      have hr1 := hrun.bit (Counts.constant u 1)
      have hgood := (((Counts.constant u 2).le hrun.length).and hr0).and hr1.not
      have hbody := Writes.branch hgood ((Writes.fixed u [true]).append (hrun.drop (Counts.constant u 2))) (Writes.fixed u [false])
      exact (Writes.branch hok hbody (Writes.fixed u [false])).eq fun z => by
        rw [← hstepSpec]
        cases validCircuitTail (n z.1) z.2.val (gatesOf z.1) with
        | nil => rfl
        | cons b rem =>
          cases b with
          | false => rfl
          | true =>
            simp only [stepFn, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
              List.drop_succ_cons, List.drop_zero]
            cases runValidGate (n z.1 + z.2.val) rem with
            | nil => simp
            | cons x xs =>
              cases x with
              | false => simp
              | true =>
                cases xs with
                | nil => simp
                | cons y suf => cases y <;> simp)
    hvBound
  have hokTail := (hwalk.length.equal (Counts.constant s 1)).and (hwalk.bit (Counts.constant s 0))
  have hokOut := hout.lt (hn.add hgc)
  exact (((h1.and h2).and hokOut).and hokTail).check fun a => by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hu1, hu2⟩, hlt⟩, hlen1, hb0⟩
      have htailEq : validCircuitTail (n a) (leadingOnes (code a)) (gatesOf a) = [true] := by
        dsimp only [leadingOnes, gatesOf]
        cases h : validCircuitTail (n a) (indexOnes.apply false (code a)).length
            (((code a).drop ((indexOnes.apply false (code a)).length + 1)).drop
              ((indexOnes.apply false ((code a).drop ((indexOnes.apply false (code a)).length + 1))).length + 1)) with
        | nil => dsimp only [leadingOnes, gatesOf] at hlen1; rw [h] at hlen1; simp at hlen1
        | cons b bs =>
          cases bs with
          | nil => dsimp only [leadingOnes, gatesOf] at hb0; rw [h] at hb0; simp at hb0; simp [hb0]
          | cons _ _ => dsimp only [leadingOnes, gatesOf] at hlen1; rw [h] at hlen1; simp at hlen1
      obtain ⟨gs, hgs⟩ := (validCircuitTail_iff _ _ _).mp htailEq
      let C : BooleanCircuit (n a) := ⟨leadingOnes (code a), gs, ⟨leadingOnes ((code a).drop (leadingOnes (code a) + 1)), hlt⟩⟩
      refine ⟨C, ?_⟩
      have h1e := (readUnary_eq_some_iff _ _ _).mp ((hasUnary_iff (code a)).mp hu1)
      have h2e := (readUnary_eq_some_iff _ _ _).mp ((hasUnary_iff ((code a).drop (leadingOnes (code a) + 1))).mp hu2)
      have hce : code a = encodeCircuit C := by
        calc code a = unary (leadingOnes (code a)) ++ (code a).drop (leadingOnes (code a) + 1) := h1e
          _ = unary (leadingOnes (code a)) ++ (unary (leadingOnes ((code a).drop (leadingOnes (code a) + 1))) ++ gatesOf a) := congrArg _ h2e
          _ = encodeCircuit C := by simp only [encodeCircuit, C, hgs, List.append_assoc]
      rw [hce]; simpa using readCircuit_encode C []
    · rintro ⟨C, hC⟩
      unfold readCircuit at hC
      cases hu1 : readUnary (code a) with
      | none => simp [hu1] at hC
      | some p1 =>
        rcases p1 with ⟨gc, r1'⟩
        obtain ⟨hgc', hr1'⟩ := leadingOnes_eq_of_readUnary hu1
        subst hr1'
        simp only [hu1, bind, Option.bind_some] at hC
        rw [← hgc'] at hu1 hC
        cases hu2 : readUnary ((code a).drop (leadingOnes (code a) + 1)) with
        | none => simp [hu2] at hC
        | some p2 =>
          rcases p2 with ⟨out', r2'⟩
          obtain ⟨hout', hr2'⟩ := leadingOnes_eq_of_readUnary hu2
          subst hr2'
          simp only [hu2, Option.bind_some] at hC
          rw [← hout'] at hu2 hC
          split at hC
          · next hlt =>
            cases hf : readFields (fun (i : Fin (leadingOnes (code a))) bs => readFormula (n a + i.val) bs.length bs)
                (((code a).drop (leadingOnes (code a) + 1)).drop (leadingOnes ((code a).drop (leadingOnes (code a) + 1)) + 1)) with
            | none => rw [hf] at hC; cases hC
            | some pf =>
              rw [hf] at hC
              simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hC
              obtain ⟨rfl, hnil⟩ := hC
              have hrf : ∀ (m : Nat) (ns : Fin m → Nat) (bs suf : List Bool)
                  (gs : ∀ i, UnboundedFormula (Fin (ns i))),
                  readFields (fun i code => readFormula (ns i) code.length code) bs = some (gs, suf) →
                  bs = encodeFields (fun i => encodeFormula (gs i)) ++ suf := by
                intro m; induction m with
                | zero => intro _ bs suf gs h; simp [readFields] at h; simp [encodeFields, h.2]
                | succ m ih =>
                  intro ns bs suf gs h
                  simp only [readFields, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨⟨hd, rest⟩, hhd, ⟨tl, suf'⟩, htl, hgs', hsuf'⟩ := h
                  dsimp only at hhd htl hgs' hsuf'
                  subst hsuf'
                  rw [readFormula_prefix hhd, ih (fun i => ns i.succ) rest suf' tl htl]
                  unfold encodeFields
                  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ← hgs', List.append_assoc]
                  rfl
              have hgs := hrf _ _ _ _ _ hf
              rw [hnil, List.append_nil] at hgs
              have hvt := (validCircuitTail_iff (n a) (leadingOnes (code a)) (gatesOf a)).mpr ⟨pf.1, hgs⟩
              have hu1' : leadingOnes (code a) < (code a).length := (hasUnary_iff (code a)).mpr hu1
              have hu2' : leadingOnes ((code a).drop (leadingOnes (code a) + 1)) < ((code a).drop (leadingOnes (code a) + 1)).length :=
                (hasUnary_iff ((code a).drop (leadingOnes (code a) + 1))).mpr hu2
              dsimp only [leadingOnes, gatesOf] at hvt hu1' hu2'
              exact ⟨⟨⟨hu1', hu2'⟩, hlt⟩, congrArg List.length hvt, congrArg (fun l => l[0]?.getD false) hvt⟩
          · cases hC

/-! ### 4. Right-to-left formula and circuit evaluation in `BitEmit` -/

private theorem scan_tag0_cons (s : TokState) (b : Bool) (u : List Bool) :
    tokenIsTag0.scan s (b :: u) = decide (s == .tag0) :: tokenIsTag0.scan (tokStep s b) u := rfl

private theorem scan_tag0_append (code suf : List Bool) (s : TokState) :
    tokenIsTag0.scan s (code ++ suf) =
      tokenIsTag0.scan s code ++ tokenIsTag0.scan (code.foldl tokStep s) suf := by
  induction code generalizing s with
  | nil => rfl
  | cons b code ih =>
    rw [List.cons_append, scan_tag0_cons, scan_tag0_cons, List.cons_append, ih]; rfl

private theorem scan_tag0_len (s : TokState) (u : List Bool) :
    (tokenIsTag0.scan s u).length = u.length := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => rw [scan_tag0_cons, List.length_cons, List.length_cons, ih]

private theorem foldl_tokStep_skipUnary (k : Nat) :
    (unary k).foldl tokStep .skipUnary = .tag0 ∧
    ∀ i < k + 1, (tokenIsTag0.scan .skipUnary (unary k))[i]?.getD false = false := by
  induction k with
  | zero => exact ⟨rfl, fun i hi => by cases i with | zero => rfl | succ _ => omega⟩
  | succ k ih =>
    refine ⟨ih.1, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact ih.2 i (by omega)

private theorem foldl_tokStep_inUnary (k : Nat) :
    (unary k).foldl tokStep .inUnaryStart = .tag0 ∧
    ∀ i < k + 1, (tokenIsTag0.scan .inUnaryStart (unary k))[i]?.getD false = false := by
  have hcont : ∀ m, (unary m).foldl tokStep .inUnaryCont = .tag0 ∧
      ∀ i < m + 1, (tokenIsTag0.scan .inUnaryCont (unary m))[i]?.getD false = false := by
    intro m; induction m with
    | zero => exact ⟨rfl, fun i hi => by cases i with | zero => rfl | succ _ => omega⟩
    | succ m ih => refine ⟨ih.1, fun i hi => ?_⟩; cases i with | zero => rfl | succ i => exact ih.2 i (by omega)
  cases k with
  | zero => exact ⟨rfl, fun i hi => by cases i with | zero => rfl | succ _ => omega⟩
  | succ k => refine ⟨(hcont k).1, fun i hi => ?_⟩; cases i with | zero => rfl | succ i => exact (hcont k).2 i (by omega)

private def rtlRange (code tags wires : List Bool) (pos len : Nat) (stk : List Bool) : List Bool :=
  (List.range len).foldl (fun acc t => evalTokenAt code tags wires (pos + len - 1 - t) acc) stk

private theorem rtlRange_zero (code tags wires : List Bool) (pos : Nat) (stk : List Bool) :
    rtlRange code tags wires pos 0 stk = stk := rfl

private theorem foldl_congr {α β : Type} {f g : β → α → β} {l : List α} (init : β)
    (h : ∀ b a, a ∈ l → f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h init x List.mem_cons_self]
    exact ih _ fun b a ha => h b a (List.mem_cons_of_mem x ha)

private theorem rtlRange_add (code tags wires : List Bool) (pos a b : Nat) (stk : List Bool) :
    rtlRange code tags wires pos (a + b) stk =
      rtlRange code tags wires pos a (rtlRange code tags wires (pos + a) b stk) := by
  unfold rtlRange
  rw [Nat.add_comm a b, List.range_add, List.foldl_append, List.foldl_map]
  have h1 : (List.range b).foldl (fun stk t => evalTokenAt code tags wires (pos + (b + a) - 1 - t) stk) stk =
      (List.range b).foldl (fun stk t => evalTokenAt code tags wires (pos + a + b - 1 - t) stk) stk :=
    foldl_congr stk fun acc t ht => by rw [List.mem_range] at ht; congr 1; omega
  rw [h1]
  exact foldl_congr _ fun acc t ht => by rw [List.mem_range] at ht; congr 1; omega

private theorem rtlRange_one (code tags wires : List Bool) (pos : Nat) (stk : List Bool) :
    rtlRange code tags wires pos 1 stk = evalTokenAt code tags wires pos stk := by
  simp [rtlRange]

private theorem rtlRange_skip (code tags wires : List Bool) (pos len : Nat) (stk : List Bool)
    (hf : ∀ i < len, tags[pos + i]?.getD false = false) :
    rtlRange code tags wires pos len stk = stk := by
  induction len generalizing pos stk with
  | zero => rfl
  | succ len ih =>
    rw [rtlRange_add, rtlRange_one, evalTokenAt, hf len (Nat.lt_succ_self len)]
    exact ih pos stk fun i hi => hf i (Nat.lt_succ_of_lt hi)

private theorem rtlRange_formula {n : Nat} (f : UnboundedFormula (Fin n)) (pre suf wires stk : List Bool)
    (hpre0 : pre.foldl tokStep .tag0 = .tag0) :
    (encodeFormula f).foldl tokStep .tag0 = .tag0 ∧
    rtlRange (pre ++ encodeFormula f ++ suf)
      (tokenIsTag0.scan .tag0 pre ++ tokenIsTag0.scan .tag0 (encodeFormula f ++ suf))
      wires pre.length (encodeFormula f).length stk =
      f.eval (fun i => wires[i.val]?.getD false) :: stk := by
  have mkAt : ∀ (e pr sf : List Bool),
      e.foldl tokStep .tag0 = .tag0 →
      (∀ i < e.length, (tokenIsTag0.scan .tag0 pr ++ tokenIsTag0.scan .tag0 (e ++ sf))[pr.length + i]?.getD false =
        (tokenIsTag0.scan .tag0 e)[i]?.getD false) ∧
      (∀ i, (pr ++ e ++ sf).drop (pr.length + i) = (e ++ sf).drop i) ∧
      (∀ i, (pr ++ e ++ sf)[pr.length + i]?.getD false = (e ++ sf)[i]?.getD false) := fun e pr sf he => by
    refine ⟨fun i hi => ?_, fun i => by rw [List.append_assoc, ← List.drop_drop, List.drop_left], fun i => ?_⟩
    · have lp : (tokenIsTag0.scan .tag0 pr).length = pr.length := scan_tag0_len ..
      have lf : (tokenIsTag0.scan .tag0 e).length = e.length := scan_tag0_len ..
      have hsc : tokenIsTag0.scan (e.foldl tokStep .tag0) sf = tokenIsTag0.scan .tag0 sf :=
        congrArg (fun st : TokState => tokenIsTag0.scan st sf) he
      rw [List.getElem?_append_right (by omega), lp, Nat.add_sub_cancel_left,
        scan_tag0_append e sf .tag0, List.getElem?_append_left (by omega)]
    · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have hlist : ∀ (j : Nat) (xs : Fin j → UnboundedFormula (Fin n)) (pr u st : List Bool),
      (∀ i : Fin j, ∀ pr' u' st', pr'.foldl tokStep .tag0 = .tag0 →
        (encodeFormula (xs i)).foldl tokStep .tag0 = .tag0 ∧
        rtlRange (pr' ++ encodeFormula (xs i) ++ u')
          (tokenIsTag0.scan .tag0 pr' ++ tokenIsTag0.scan .tag0 (encodeFormula (xs i) ++ u'))
          wires pr'.length (encodeFormula (xs i)).length st' =
            (xs i).eval (fun a => wires[a.val]?.getD false) :: st') →
      pr.foldl tokStep .tag0 = .tag0 →
      ((List.finRange j).flatMap fun i => encodeFormula (xs i)).foldl tokStep .tag0 = .tag0 ∧
      rtlRange (pr ++ (List.finRange j).flatMap (fun i => encodeFormula (xs i)) ++ u)
        (tokenIsTag0.scan .tag0 pr ++ tokenIsTag0.scan .tag0 ((List.finRange j).flatMap (fun i => encodeFormula (xs i)) ++ u))
        wires pr.length ((List.finRange j).flatMap fun i => encodeFormula (xs i)).length st =
          List.ofFn (fun i => (xs i).eval (fun a => wires[a.val]?.getD false)) ++ st := by
    intro j; induction j with
    | zero => intro _ pr u st _ _; exact ⟨rfl, rfl⟩
    | succ j ihj =>
      intro xs pr u st hxs hpr
      obtain ⟨h0f, h0r⟩ := hxs 0 pr ((List.finRange j).flatMap (fun i => encodeFormula (xs i.succ)) ++ u)
        (List.ofFn (fun i : Fin j => (xs i.succ).eval (fun a => wires[a.val]?.getD false)) ++ st) hpr
      have hpr1 : (pr ++ encodeFormula (xs 0)).foldl tokStep .tag0 = .tag0 := by
        simp [List.foldl_append, hpr, h0f]
      obtain ⟨htf, htr⟩ := ihj (fun i => xs i.succ) (pr ++ encodeFormula (xs 0)) u st (fun i => hxs i.succ) hpr1
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append, rtlRange_add, List.ofFn_succ]
      refine ⟨by simp [List.foldl_append, h0f, htf], ?_⟩
      have hs1 : tokenIsTag0.scan .tag0 (pr ++ encodeFormula (xs 0)) =
          tokenIsTag0.scan .tag0 pr ++ tokenIsTag0.scan .tag0 (encodeFormula (xs 0)) :=
        (scan_tag0_append pr _ .tag0).trans (congrArg _ (congrArg (fun st : TokState => tokenIsTag0.scan st _) hpr))
      have hs2 : tokenIsTag0.scan .tag0 (encodeFormula (xs 0) ++ ((List.finRange j).flatMap (fun i => encodeFormula (xs i.succ)) ++ u)) =
          tokenIsTag0.scan .tag0 (encodeFormula (xs 0)) ++ tokenIsTag0.scan .tag0 ((List.finRange j).flatMap (fun i => encodeFormula (xs i.succ)) ++ u) :=
        (scan_tag0_append _ _ .tag0).trans (congrArg _ (congrArg (fun st : TokState => tokenIsTag0.scan st _) h0f))
      rw [hs1, List.length_append] at htr
      simp only [List.append_assoc, hs2] at h0r htr ⊢
      rw [htr, h0r]; rfl
  have hEvalAt : ∀ (code tags : List Bool) (pos : Nat) (st : List Bool) (b0 b1 b2 : Bool),
      tags[pos]?.getD false = true → code[pos]?.getD false = b0 →
      code[pos + 1]?.getD false = b1 → code[pos + 2]?.getD false = b2 →
      evalTokenAt code tags wires pos st =
        if !b0 && !b1 then b2 :: st
        else if !b0 && b1 then
          if !b2 then (wires[leadingOnes (code.drop (pos + 3))]?.getD false) :: st
          else (!(st[0]?.getD false)) :: st.drop 1
        else if b0 && !b1 then
          let k := leadingOnes (code.drop (pos + 3))
          (if !b2 then (st.take k).all id else (st.take k).any id) :: st.drop k
        else st := fun code tags pos st b0 b1 b2 ht h0 h1 h2 => by
    unfold evalTokenAt; dsimp only; rw [ht, h0, h1, h2]; rfl
  induction f generalizing pre suf stk with
  | literal b =>
    refine ⟨rfl, ?_⟩
    obtain ⟨htagAt, _, hgetAt⟩ := mkAt (encodeFormula (.literal b : UnboundedFormula (Fin n))) pre suf rfl
    have hl : (encodeFormula (.literal b : UnboundedFormula (Fin n))).length = 1 + 2 := rfl
    rw [hl, rtlRange_add, rtlRange_skip _ _ _ (pre.length + 1) 2 _ (fun i hi => by
      rw [Nat.add_assoc, htagAt (1 + i) (by simp [encodeFormula]; omega)]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> rfl), rtlRange_one]
    rw [hEvalAt _ _ pre.length stk false false b (htagAt 0 (by simp [encodeFormula])) (hgetAt 0) (hgetAt 1) (hgetAt 2)]; rfl
  | input j =>
    have hu := foldl_tokStep_inUnary j.val
    have hf0 : (encodeFormula (.input j : UnboundedFormula (Fin n))).foldl tokStep .tag0 = .tag0 := by
      simpa [encodeFormula, List.foldl_append, tokStep] using hu.1
    refine ⟨hf0, ?_⟩
    obtain ⟨htagAt, hcodeAt, hgetAt⟩ := mkAt _ pre suf hf0
    have hl : (encodeFormula (.input j : UnboundedFormula (Fin n))).length = 1 + (2 + (j.val + 1)) := by
      simp [encodeFormula, unary_length]; omega
    rw [hl, rtlRange_add, rtlRange_skip _ _ _ (pre.length + 1) _ _ (fun i hi => by
      rw [Nat.add_assoc, htagAt (1 + i) (by simp [encodeFormula, unary_length]; omega)]
      match i with
      | 0 | 1 => rfl
      | i + 2 => rw [show 1 + (i + 2) = i + 3 by omega]; exact hu.2 i (by omega)), rtlRange_one]
    rw [hEvalAt _ _ pre.length stk false true false (htagAt 0 (by simp [encodeFormula])) (hgetAt 0) (hgetAt 1) (hgetAt 2)]
    dsimp only; rw [hcodeAt 3]
    simp [encodeFormula, leadingOnes, first_ones]
  | neg p ih =>
    have hpre' : (pre ++ [false, true, true]).foldl tokStep .tag0 = .tag0 := by
      rw [List.foldl_append, hpre0]; rfl
    obtain ⟨hpF, hpR⟩ := ih (pre ++ [false, true, true]) suf stk hpre'
    have hf0 : (encodeFormula p.neg).foldl tokStep .tag0 = .tag0 := by
      simpa [encodeFormula, List.foldl_append, tokStep] using hpF
    refine ⟨hf0, ?_⟩
    obtain ⟨htagAt, _, hgetAt⟩ := mkAt _ pre suf hf0
    have hscan' : tokenIsTag0.scan .tag0 (pre ++ [false, true, true]) ++ tokenIsTag0.scan .tag0 (encodeFormula p ++ suf) =
        tokenIsTag0.scan .tag0 pre ++ tokenIsTag0.scan .tag0 (encodeFormula p.neg ++ suf) := by
      have hs0 : tokenIsTag0.scan (pre.foldl tokStep .tag0) [false, true, true] = tokenIsTag0.scan .tag0 [false, true, true] :=
        congrArg (fun st : TokState => tokenIsTag0.scan st [false, true, true]) hpre0
      rw [scan_tag0_append pre [false, true, true] .tag0, hs0, List.append_assoc]
      rfl
    have hcode' : pre ++ [false, true, true] ++ encodeFormula p ++ suf = pre ++ encodeFormula p.neg ++ suf := by
      simp [encodeFormula, List.append_assoc]
    have hl : (encodeFormula p.neg).length = 1 + (2 + (encodeFormula p).length) := by simp [encodeFormula]; omega
    rw [hl, rtlRange_add, rtlRange_add]
    rw [hcode', hscan', List.length_append, show ([false, true, true] : List Bool).length = 3 from rfl] at hpR
    rw [show pre.length + 1 + 2 = pre.length + 3 by omega, hpR,
      rtlRange_skip _ _ _ (pre.length + 1) 2 _ (fun i hi => by
        rw [Nat.add_assoc, htagAt (1 + i) (by simp [encodeFormula]; omega)]
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl), rtlRange_one]
    rw [hEvalAt _ _ pre.length _ false true true (htagAt 0 (by simp [encodeFormula])) (hgetAt 0) (hgetAt 1) (hgetAt 2)]; rfl
  | @all k args ih | @any k args ih =>
    have hagg : ∀ d : Bool,
        let body := [true, false, d] ++ unary k ++ (List.finRange k).flatMap fun i => encodeFormula (args i)
        body.foldl tokStep .tag0 = .tag0 ∧
        rtlRange (pre ++ body ++ suf)
          (tokenIsTag0.scan .tag0 pre ++ tokenIsTag0.scan .tag0 (body ++ suf))
          wires pre.length body.length stk =
          (if !d then (List.ofFn fun i => (args i).eval fun a => wires[a.val]?.getD false).all id
           else (List.ofFn fun i => (args i).eval fun a => wires[a.val]?.getD false).any id) :: stk := by
      intro d body
      have hhdr : ([true, false, d] ++ unary k).foldl tokStep .tag0 = .tag0 := by
        rw [List.foldl_append]; exact (foldl_tokStep_skipUnary k).1
      have hpre' : (pre ++ ([true, false, d] ++ unary k)).foldl tokStep .tag0 = .tag0 := by
        rw [List.foldl_append, hpre0, hhdr]
      obtain ⟨hLf, hLr⟩ := hlist k args (pre ++ ([true, false, d] ++ unary k)) suf stk (fun i => ih i) hpre'
      have hf0 : body.foldl tokStep .tag0 = .tag0 := by
        simp only [body, List.foldl_append, hhdr, hLf]
      refine ⟨hf0, ?_⟩
      obtain ⟨htagAt, hcodeAt, hgetAt⟩ := mkAt body pre suf hf0
      have hsc : tokenIsTag0.scan .tag0 (pre ++ ([true, false, d] ++ unary k)) ++
          tokenIsTag0.scan .tag0 ((List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf) =
          tokenIsTag0.scan .tag0 pre ++ tokenIsTag0.scan .tag0 (body ++ suf) := by
        have hs0 : tokenIsTag0.scan (pre.foldl tokStep .tag0) ([true, false, d] ++ unary k) =
            tokenIsTag0.scan .tag0 ([true, false, d] ++ unary k) :=
          congrArg (fun st : TokState => tokenIsTag0.scan st ([true, false, d] ++ unary k)) hpre0
        have hs1 : tokenIsTag0.scan (([true, false, d] ++ unary k).foldl tokStep .tag0)
              ((List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf) =
            tokenIsTag0.scan .tag0 ((List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf) :=
          congrArg (fun st : TokState => tokenIsTag0.scan st _) hhdr
        rw [scan_tag0_append pre _ .tag0, hs0, List.append_assoc]
        congr 1; dsimp only [body]; rw [List.append_assoc, scan_tag0_append ([true, false, d] ++ unary k) _ .tag0, hs1]
      have hcd : pre ++ ([true, false, d] ++ unary k) ++ (List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf =
          pre ++ body ++ suf := by simp [body, List.append_assoc]
      have hpl : (pre ++ ([true, false, d] ++ unary k)).length = pre.length + 1 + (2 + (k + 1)) := by
        simp [unary_length]; omega
      have hl : body.length = 1 + ((2 + (k + 1)) + ((List.finRange k).flatMap fun i => encodeFormula (args i)).length) := by
        simp [body, unary_length]; omega
      rw [hcd, hsc, hpl] at hLr
      rw [hl, rtlRange_add, rtlRange_add, hLr,
        rtlRange_skip _ _ _ (pre.length + 1) (2 + (k + 1)) _ (fun i hi => by
          rw [Nat.add_assoc, htagAt (1 + i) (by simp [body, unary_length]; omega)]
          match i with
          | 0 | 1 => rfl
          | i + 2 =>
            rw [show 1 + (i + 2) = i + 3 by omega]
            dsimp only [body]; rw [List.append_assoc]
            change (tokenIsTag0.scan .skipUnary (unary k ++ (List.finRange k).flatMap fun j => encodeFormula (args j)))[i]?.getD false = false
            rw [scan_tag0_append, List.getElem?_append_left (by rw [scan_tag0_len, unary_length]; omega)]
            exact (foldl_tokStep_skipUnary k).2 i (by omega)), rtlRange_one]
      rw [hEvalAt _ _ pre.length _ true false d (htagAt 0 (by simp [body])) (hgetAt 0) (hgetAt 1) (hgetAt 2)]
      dsimp only; rw [hcodeAt 3]
      simp only [body, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
        show leadingOnes (unary k ++ _) = k from by simp [leadingOnes, first_ones]]
      have htk : (List.ofFn (fun i : Fin k => (args i).eval (fun a => wires[a.val]?.getD false))).length = k := by simp
      rw [List.take_left' htk, List.drop_left' htk]; rfl
    have hAll : ∀ (g : Fin k → Bool), (List.ofFn g).all id = (List.finRange k).all g := fun g =>
      Bool.eq_iff_iff.mpr <| by simp [List.all_eq_true]
    have hAny : ∀ (g : Fin k → Bool), (List.ofFn g).any id = (List.finRange k).any g := fun g =>
      Bool.eq_iff_iff.mpr <| by simp [List.any_eq_true]
    first
      | (have h := hagg false; dsimp only at h
         simp only [encodeFormula, List.append_assoc] at h ⊢
         exact ⟨h.1, h.2.trans (by
           congr 1; simp only [Bool.not_false, ↓reduceIte]; rw [hAll]
           exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true, UnboundedFormula.eval_all]))⟩)
      | (have h := hagg true; dsimp only at h
         simp only [encodeFormula, List.append_assoc] at h ⊢
         exact ⟨h.1, h.2.trans (by
           congr 1; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hAny]
           exact Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, UnboundedFormula.eval_any]))⟩)

theorem evalFormulaRTL_eq {n : Nat} (f : UnboundedFormula (Fin n)) (wires : List Bool) :
    (evalFormulaRTL (encodeFormula f) wires)[0]?.getD false =
      f.eval (fun i => wires[i.val]?.getD false) := by
  have h := (rtlRange_formula f [] [] wires [] rfl).2
  simp only [List.nil_append, List.append_nil, List.length_nil, rtlRange, Nat.zero_add] at h
  change (evalFormulaRTL (encodeFormula f) wires)[0]?.getD false = _
  have heq : evalFormulaRTL (encodeFormula f) wires =
      f.eval (fun i => wires[i.val]?.getD false) :: [] := h
  rw [heq]; rfl

theorem evalFormulaRTL_writes {A : Type} {s : A → List Bool} {code wires : A → List Bool}
    (hc : Writes s code) (hw : Writes s wires) :
    Writes s fun a => evalFormulaRTL (code a) (wires a) := by
  have htags := hc.map (BitEmit.stream tokenIsTag0 false)
  let stepF (a : A) (t : Nat) : List Bool :=
    (List.range t).foldl (fun stk i => evalTokenAt (code a) (tokenIsTag0.apply false (code a)) (wires a) ((code a).length - 1 - i) stk) []
  have hEvalLen : ∀ (cd tg wr : List Bool) (pos : Nat) (st : List Bool),
      (evalTokenAt cd tg wr pos st).length ≤ st.length + 1 := by
    intro cd tg wr pos st; unfold evalTokenAt
    cases tg[pos]?.getD false with
    | false => simp
    | true =>
      cases cd[pos]?.getD false <;> cases cd[pos + 1]?.getD false <;> cases cd[pos + 2]?.getD false <;>
        simp
  have hlen : ∀ a t, t ≤ (code a).length → (stepF a t).length ≤ (code a).length := by
    intro a t ht
    have hle : ∀ m, (stepF a m).length ≤ m := by
      intro m; induction m with
      | zero => simp [stepF]
      | succ m ih =>
        have hst : stepF a (m + 1) = evalTokenAt (code a) (tokenIsTag0.apply false (code a)) (wires a) ((code a).length - 1 - m) (stepF a m) := by
          simp only [stepF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hst]; exact (hEvalLen ..).trans (by omega)
    exact (hle t).trans ht
  have hrun := Writes.boundedSteps hc.length hc.length stepF (Writes.fixed s [])
    (fun u src idx cur => by
      let uc := hc.pull Sigma.fst src
      let ut := htags.pull Sigma.fst src
      let uw := hw.pull Sigma.fst src
      let pos := (uc.length.sub (Counts.constant u 1)).sub idx
      have isT := ut.bit pos
      have b0 := uc.bit pos
      have b1 := uc.bit (pos.add (Counts.constant u 1))
      have b2 := uc.bit (pos.add (Counts.constant u 2))
      have hk := (uc.drop (pos.add (Counts.constant u 3))).ones
      have hlit := b2.append cur
      have hinp := (uw.bit hk).append cur
      have hneg := (cur.bit (Counts.constant u 0)).not.append (cur.drop (Counts.constant u 1))
      let tk' := cur.take hk
      have hcnt : Counts u (fun z => ((stepF z.1 z.2.val).take (leadingOnes ((code z.1).drop ((code z.1).length - 1 - z.2.val + 3)))).count true) :=
        ((tk'.length.filter (fun z j => ((stepF z.1 z.2.val).take _)[j.val]?.getD false)
          ((tk'.row _).bit (Counts.column u _)))).same fun z => by
          have : ∀ (l : List Bool), (∑ i : Fin l.length, if l[i.val]?.getD false then 1 else 0) = l.count true := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih =>
              rw [List.length_cons, Fin.sum_univ_succ]
              simp only [Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, ih, List.count_cons]
              cases x <;> simp; omega
          exact this _
      have hres := Writes.branch b2.not (hcnt.equal tk'.length) ((Counts.constant u 0).lt hcnt)
      have hagg := hres.append (cur.drop hk)
      have body := Writes.branch (b0.not.and b1.not) hlit
        (Writes.branch (b0.not.and b1) (Writes.branch b2.not hinp hneg)
          (Writes.branch (b0.and b1.not) hagg cur))
      exact (Writes.branch isT body cur).eq fun z => by
        simp only [stepF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, evalTokenAt]
        set p := (code z.1).length - 1 - z.2.val
        cases (tokenIsTag0.apply false (code z.1))[p]?.getD false with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, leadingOnes]
          have hAllEq : ∀ l : List Bool, decide (l.count true = l.length) = l.all id := fun l =>
            Bool.eq_iff_iff.mpr (by simp [List.count_eq_length])
          have hAnyEq : ∀ l : List Bool, decide (0 < l.count true) = l.any id := fun l =>
            Bool.eq_iff_iff.mpr (by simp [List.count_pos_iff])
          cases (code z.1)[p]?.getD false <;> cases (code z.1)[p + 1]?.getD false <;> cases (code z.1)[p + 2]?.getD false <;>
            simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, and_true]
          all_goals first | rfl | exact hAllEq _ | exact hAnyEq _)
    hlen
  exact hrun

/-- Evaluate a valid `BooleanCircuit` encoding `code = encodeCircuit C` on input `x` (of length `n`). -/
def evalCircuitBit (n : Nat) (code x : List Bool) : Bool :=
  let gc := leadingOnes code
  let r1 := code.drop (gc + 1)
  let out := leadingOnes r1
  let gates := r1.drop (out + 1)
  let step (i : Nat) (st : List Bool × List Bool) : List Bool × List Bool :=
    let (wires, rem) := st
    let suf := (runValidGate (n + i) rem).drop 2
    let gateCode := rem.take (rem.length - suf.length)
    let b := (evalFormulaRTL gateCode wires)[0]?.getD false
    (wires ++ [b], suf)
  let finalWires := ((List.range gc).foldl (fun st i => step i st) (x, gates)).1
  finalWires[out]?.getD false

theorem evalCircuitBit_eq {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    evalCircuitBit n (encodeCircuit C) (List.ofFn x) = C.eval x := by
  have hlo : ∀ m u, leadingOnes (unary m ++ u) = m ∧ (unary m ++ u).drop (m + 1) = u := fun m u =>
    ⟨by simp [leadingOnes, first_ones], List.drop_left' (unary_length m)⟩
  let step (i : Nat) (st : List Bool × List Bool) : List Bool × List Bool :=
    let (wires, rem) := st
    let suf := (runValidGate (n + i) rem).drop 2
    let gateCode := rem.take (rem.length - suf.length)
    let b := (evalFormulaRTL gateCode wires)[0]?.getD false
    (wires ++ [b], suf)
  have hinv : ∀ k (hk : k ≤ C.gateCount),
      (List.range k).foldl (fun st i => step i st)
        (List.ofFn x, encodeFields fun i => encodeFormula (C.gate i)) =
      (List.ofFn (C.values x k hk), ((List.finRange C.gateCount).drop k).flatMap fun i => encodeFormula (C.gate i)) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [List.range_zero, List.foldl_nil, List.drop_zero, encodeFields, Prod.mk.injEq, and_true]
      apply List.ext_getElem (by simp); intro i hi _; simp [BooleanCircuit.values]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
      have hdrop : (List.finRange C.gateCount).drop k =
          ⟨k, hk⟩ :: (List.finRange C.gateCount).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      let rest := ((List.finRange C.gateCount).drop (k + 1)).flatMap fun i => encodeFormula (C.gate i)
      rw [hdrop, List.flatMap_cons]
      have hrg : runValidGate (n + k) (encodeFormula (C.gate ⟨k, hk⟩) ++ rest) = true :: false :: rest :=
        (validGateStep_iff (n + k) 1 _ rest _ le_rfl).mpr
          ⟨encodeFormula (C.gate ⟨k, hk⟩), rfl, ⟨C.gate ⟨k, hk⟩, [], by simp, rfl⟩⟩
      simp only [step, Prod.mk.injEq]
      rw [show runValidGate (n + k) (encodeFormula (C.gate ⟨k, hk⟩) ++ List.flatMap (fun i => encodeFormula (C.gate i)) (List.drop (k + 1) (List.finRange C.gateCount))) =
          true :: false :: rest from hrg]
      simp only [List.drop_succ_cons, List.drop_zero]
      have htake : List.take ((encodeFormula (C.gate ⟨k, hk⟩) ++ rest).length - rest.length)
          (encodeFormula (C.gate ⟨k, hk⟩) ++ rest) = encodeFormula (C.gate ⟨k, hk⟩) := by
        rw [show (encodeFormula (C.gate ⟨k, hk⟩) ++ rest).length - rest.length = (encodeFormula (C.gate ⟨k, hk⟩)).length by simp]
        exact List.take_left
      dsimp only [rest] at htake
      rw [htake, evalFormulaRTL_eq]
      have hrun := BooleanCircuit.values_run C x
      have hev : (C.gate ⟨k, hk⟩).eval (fun i => (List.ofFn (C.values x k (Nat.le_of_succ_le hk)))[i.val]?.getD false) =
          (C.gate ⟨k, hk⟩).eval (C.values x k (Nat.le_of_succ_le hk)) := by
        congr 1; funext i; simp [i.isLt]
      rw [hev]
      refine ⟨?_, rfl⟩
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_ofFn, BooleanCircuit.values]
      by_cases hik : i < n + k
      · rw [List.getElem_append_left (by simp; exact hik), List.getElem_ofFn,
          show (⟨i, by omega⟩ : Fin (n + k + 1)) = (⟨i, hik⟩ : Fin (n + k)).castSucc from rfl, Fin.snoc_castSucc]
      · have hie : i = n + k := by simp at hi; omega
        subst hie
        exact (List.getElem_append_right (by simp)).trans (by
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
          exact (Fin.snoc_last (α := fun _ => Bool) ((C.gate ⟨k, hk⟩).eval (C.values x k (Nat.le_of_succ_le hk)))
            (C.values x k (Nat.le_of_succ_le hk))).symm)
  unfold evalCircuitBit
  simp only [encodeCircuit, List.append_assoc, (hlo _ _).1, (hlo _ _).2]
  rw [hinv C.gateCount le_rfl]
  simp [BooleanCircuit.eval, C.output.isLt]

theorem read_frame {A : Type} {s : A → List Bool} {w r : A → List Bool}
    (h : Writes s fun a => frame (w a) (r a)) : Writes s w ∧ Writes s r :=
  let ⟨hlen, hrest⟩ := Writes.splitUnary (s := s) (n := fun a => (w a).length) (w := fun a => w a ++ r a)
    (h.eq fun a => by simp [frame, List.append_assoc])
  ⟨(hrest.take hlen).eq fun _ => List.take_left, (hrest.drop hlen).eq fun _ => List.drop_left⟩

theorem evalCircuitBit_tests {A : Type} {s : A → List Bool} {n : A → Nat} {code x : A → List Bool}
    (hn : Counts s n) (hc : Writes s code) (hx : Writes s x) :
    Tests s fun a => evalCircuitBit (n a) (code a) (x a) := by
  have hgc := hc.ones
  have hr1 := hc.drop (hgc.add (Counts.constant s 1))
  have hout := hr1.ones
  have hgates := hr1.drop (hout.add (Counts.constant s 1))
  let step (a : A) (i : Nat) (st : List Bool × List Bool) : List Bool × List Bool :=
    let (wires, rem) := st
    let suf := (runValidGate (n a + i) rem).drop 2
    let gateCode := rem.take (rem.length - suf.length)
    let b := (evalFormulaRTL gateCode wires)[0]?.getD false
    (wires ++ [b], suf)
  let pairOf (a : A) (k : Nat) := (List.range k).foldl (fun st i => step a i st) (x a, (code a).drop (leadingOnes (code a) + 1) |>.drop (leadingOnes ((code a).drop (leadingOnes (code a) + 1)) + 1))
  let v (a : A) (k : Nat) := frame (pairOf a k).1 (pairOf a k).2
  have hbd : ∀ a k, k ≤ leadingOnes (code a) →
      (v a k).length ≤ 2 * ((x a).length + leadingOnes (code a)) + 1 + ((code a).drop (leadingOnes (code a) + 1) |>.drop (leadingOnes ((code a).drop (leadingOnes (code a) + 1)) + 1)).length + leadingOnes (code a) := by
    intro a k hk
    have hwl : (pairOf a k).1.length = (x a).length + k := by
      clear hk; induction k with
      | zero => simp [pairOf]
      | succ k ih =>
        have hstep : pairOf a (k + 1) = step a k (pairOf a k) := by
          simp only [pairOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep]; dsimp only [step]; rw [List.length_append, List.length_singleton, ih, Nat.add_assoc]
    have hrl : (pairOf a k).2.length ≤ ((code a).drop (leadingOnes (code a) + 1) |>.drop (leadingOnes ((code a).drop (leadingOnes (code a) + 1)) + 1)).length + k := by
      clear hk hwl; induction k with
      | zero => simp [pairOf]
      | succ k ih =>
        have hstep : pairOf a (k + 1) = step a k (pairOf a k) := by
          simp only [pairOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep]; dsimp only [step]
        have hiter : ∀ m (u : List Bool), ((validGateStep m)^[u.length] (true :: unary 1 ++ u)).length ≤ 3 + u.length := by
          intro m u
          have hle : ∀ t, ((validGateStep m)^[t] (true :: unary 1 ++ u)).length ≤ 3 + u.length ∧ (validGateStep m)^[t] (true :: unary 1 ++ u) ≠ [] := by
            intro t; induction t with
            | zero => simp [unary_length]
            | succ t iht =>
              rw [Function.iterate_succ_apply']
              refine ⟨(validGateStep_len_le m _ iht.2).trans iht.1, ?_⟩
              cases hst : (validGateStep m)^[t] (true :: unary 1 ++ u) with
              | nil => exact (iht.2 hst).elim
              | cons b bs =>
                cases b with
                | false => simp [validGateStep]
                | true => dsimp only [validGateStep]; split_ifs <;> simp
          exact (hle u.length).1
        have hrg := hiter (n a + k) (pairOf a k).2
        calc (List.drop 2 (runValidGate (n a + k) (pairOf a k).2)).length
            = (runValidGate (n a + k) (pairOf a k).2).length - 2 := List.length_drop
          _ ≤ 1 + (pairOf a k).2.length := by dsimp only [runValidGate]; omega
          _ ≤ ((code a).drop (leadingOnes (code a) + 1) |>.drop (leadingOnes ((code a).drop (leadingOnes (code a) + 1)) + 1)).length + (k + 1) := by
              rw [Nat.add_comm 1, ← Nat.add_assoc]; exact Nat.add_le_add_right ih 1
    simp only [v, frame, List.length_append, unary_length]; omega
  have unpairFrame : ∀ {B : Type} {t : B → List Bool} {w r : B → List Bool},
      (Writes t fun b => frame (w b) (r b)) → Writes t w ∧ Writes t r := fun {B} {t} {w} {r} h =>
    let ⟨hlen, hrest⟩ := Writes.splitUnary (s := t) (n := fun b => (w b).length) (w := fun b => w b ++ r b)
      (h.eq fun b => by simp [frame, List.append_assoc])
    ⟨(hrest.take hlen).eq fun b => List.take_left, (hrest.drop hlen).eq fun b => List.drop_left⟩
  let cap := ((((Counts.constant s 2).mul (hx.length.add hgc)).add (Counts.constant s 1)).add hgates.length).add hgc
  have hrun := Writes.boundedSteps hgc cap v (hx.pair hgates |>.eq fun _ => rfl)
    (fun u src idx cur => by
      let un := hn.pull Sigma.fst src
      obtain ⟨uw, ur⟩ := unpairFrame (t := u) (w := fun z => (pairOf z.1 z.2.val).1) (r := fun z => (pairOf z.1 z.2.val).2) cur
      have hsuf := (runValidGate_writes (un.add idx) ur).drop (Counts.constant u 2)
      have hgate := ur.take (ur.length.sub hsuf.length)
      have hb := (evalFormulaRTL_writes hgate uw).bit (Counts.constant u 0)
      exact ((uw.append hb).pair hsuf).eq fun z => by
        simp only [v, pairOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, step])
    hbd
  have hfinal := (unpairFrame (t := s) (w := fun a => (pairOf a (leadingOnes (code a))).1)
    (r := fun a => (pairOf a (leadingOnes (code a))).2) hrun).1
  exact (hfinal.bit hout).same fun _ => rfl

end NPOracle.GameComplexity
