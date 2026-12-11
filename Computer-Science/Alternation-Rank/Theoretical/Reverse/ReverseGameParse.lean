import Theoretical.Reverse.ReverseGameUtil

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding

/-! ### `parseStep` soundness and completeness vs `ActualRankEncoding.readCircuit` -/

private theorem encodeFormula_step {arity count done : Nat}
    (p : UnboundedFormula (Fin (arity + done))) : ∀ (pend : Nat) (suffix : List Bool),
    (parseStep arity count)^[p.size] ⟨true, done + 1, pend + 1, encodeFormula p ++ suffix⟩ =
      ⟨true, done + 1, pend, suffix⟩ := by
  induction p with
  | literal _ => intro _ _; rfl
  | input i =>
    intro _ _
    simp [UnboundedFormula.size, encodeFormula, parseStep, readUnary_encode, i.isLt]
  | neg _ ih =>
    intro pend suffix
    rw [UnboundedFormula.size, Nat.add_comm 1, Function.iterate_succ_apply]
    exact ih pend suffix
  | all args ih | any args ih =>
    rename_i k
    intro pend suffix
    rw [UnboundedFormula.size, Nat.add_comm 1, Function.iterate_succ_apply]
    have hargs : ∀ (xs : List (Fin k)) (pd : Nat),
        (parseStep arity count)^[(xs.map fun i => (args i).size).sum]
          ⟨true, done + 1, pd + xs.length, xs.flatMap (fun i => encodeFormula (args i)) ++ suffix⟩ =
        ⟨true, done + 1, pd, suffix⟩ := by
      intro xs
      induction xs with
      | nil => intro pd; rfl
      | cons i xs ixs =>
        intro pd
        rw [List.map_cons, List.sum_cons, Nat.add_comm (args i).size, Function.iterate_add_apply,
          List.length_cons, show pd + (xs.length + 1) = (pd + xs.length) + 1 by omega,
          List.flatMap_cons, List.append_assoc, ih i]
        exact ixs pd
    simpa [encodeFormula, List.length_finRange, parseStep, List.append_assoc, readUnary_encode] using
      hargs (List.finRange k) pend

private theorem parseStep_fixed_done (arity count : Nat) (rem : List Bool) :
    parseStep arity count ⟨true, count, 0, rem⟩ = ⟨true, count, 0, rem⟩ := by
  simp [parseStep]

private theorem parseStep_fixed_false (arity count done pend : Nat) (rem : List Bool) :
    parseStep arity count ⟨false, done, pend, rem⟩ = ⟨false, done, pend, rem⟩ := by
  simp [parseStep]

theorem readCircuit_parse_complete {arity : Nat} {bits suffix : List Bool} {C : BooleanCircuit arity}
    (hr : readCircuit arity bits = some (C, suffix)) :
    ∃ afterWire, bits = unary C.gateCount ++ unary C.output.val ++ afterWire ∧
      (parseStep arity C.gateCount)^[afterWire.length] ⟨true, 0, 0, afterWire⟩ =
        ⟨true, C.gateCount, 0, suffix⟩ := by
  have hpre := readCircuit_prefix hr
  refine ⟨encodeFields (fun i => encodeFormula (C.gate i)) ++ suffix,
    by rw [hpre]; simp [encodeCircuit, List.append_assoc], ?_⟩
  have hrun : ∀ (k : Nat) (_ : k ≤ C.gateCount),
      (parseStep arity C.gateCount)^[k + (((List.finRange C.gateCount).take k).map fun i => (C.gate i).size).sum]
        ⟨true, 0, 0, encodeFields (fun i => encodeFormula (C.gate i)) ++ suffix⟩ =
      ⟨true, k, 0, ((List.finRange C.gateCount).drop k).flatMap (fun i => encodeFormula (C.gate i)) ++ suffix⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [encodeFields]
    | succ k ih =>
      intro hk
      have hlt : k < C.gateCount := hk
      let idx : Fin C.gateCount := ⟨k, hlt⟩
      have htake : (List.finRange C.gateCount).take (k + 1) =
          (List.finRange C.gateCount).take k ++ [idx] := by
        rw [List.take_succ_eq_append_getElem (by simp; exact hlt)]; simp [idx]
      have hdrop : (List.finRange C.gateCount).drop k =
          idx :: (List.finRange C.gateCount).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; exact hlt)]; simp [idx]
      have hexp : k + 1 + (((List.finRange C.gateCount).take (k + 1)).map fun i => (C.gate i).size).sum =
          (C.gate idx).size + (1 + (k + (((List.finRange C.gateCount).take k).map fun i => (C.gate i).size).sum)) := by
        rw [htake, List.map_append, List.sum_append]; simp; omega
      rw [hexp, Function.iterate_add_apply, Function.iterate_add_apply, ih (Nat.le_of_lt hlt)]
      simp only [Function.iterate_one, parseStep, Bool.not_true, Bool.false_eq_true, ite_false,
        ite_true, hlt, hdrop, List.flatMap_cons, List.append_assoc]
      exact encodeFormula_step (C.gate idx) 0 _
  have hall := hrun C.gateCount (Nat.le_refl _)
  simp only [List.take_of_length_le (show (List.finRange C.gateCount).length ≤ C.gateCount by simp),
    List.drop_of_length_le (show (List.finRange C.gateCount).length ≤ C.gateCount by simp),
    List.flatMap_nil, List.nil_append] at hall
  have hle : C.gateCount + ((List.finRange C.gateCount).map fun i => (C.gate i).size).sum ≤
      (encodeFields (fun i => encodeFormula (C.gate i)) ++ suffix).length := by
    have aux : ∀ (xs : List (Fin C.gateCount)),
        xs.length + (xs.map fun i => (C.gate i).size).sum ≤
          (xs.flatMap fun i => encodeFormula (C.gate i)).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
        have := (formula_lengths (C.gate i)).1; omega
    have h := aux (List.finRange C.gateCount)
    simp only [List.length_finRange] at h
    unfold encodeFields; rw [List.length_append]; omega
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hall,
    Function.iterate_fixed (parseStep_fixed_done arity C.gateCount suffix)]

private theorem parseStep_false_ne (arity count t done pend : Nat) (r suf : List Bool) :
    (parseStep arity count)^[t] ⟨false, done, pend, r⟩ ≠ ⟨true, count, 0, suf⟩ := by
  rw [Function.iterate_fixed (parseStep_fixed_false _ _ _ _ _)]
  intro he; cases he

private theorem parseStep_sound_pend (arity count done : Nat) :
    ∀ (t pend : Nat) (bs suf : List Bool),
      (parseStep arity count)^[t] ⟨true, done + 1, pend, bs⟩ = ⟨true, count, 0, suf⟩ →
      ∃ (mid : List Bool) (ps : List (UnboundedFormula (Fin (arity + done)))) (t' : Nat),
        ps.length = pend ∧ bs = ps.flatMap encodeFormula ++ mid ∧ t' ≤ t ∧
        (parseStep arity count)^[t'] ⟨true, done + 1, 0, mid⟩ = ⟨true, count, 0, suf⟩
  | t, 0, bs, suf, h => ⟨bs, [], t, rfl, rfl, Nat.le_refl _, h⟩
  | 0, _ + 1, _, _, h => by cases h
  | t + 1, pend + 1, bs, suf, h => by
    rw [Function.iterate_succ_apply] at h
    rcases bs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, rest⟩⟩⟩
    all_goals try exact (parseStep_false_ne arity count t _ _ _ suf h).elim
    · obtain ⟨mid, ps, t', hlen, hbs, _, hend⟩ := parseStep_sound_pend arity count done t pend rest suf h
      exact ⟨mid, .literal c :: ps, t', by simp [hlen], by simp [hbs, encodeFormula], by omega, hend⟩
    · cases c with
      | false =>
        have hs : parseStep arity count ⟨true, done + 1, pend + 1, false :: true :: false :: rest⟩ =
            match readUnary rest with
            | some (v, tail) => if v < arity + done then ⟨true, done + 1, pend, tail⟩ else ⟨false, 0, 0, []⟩
            | none => ⟨false, 0, 0, []⟩ := rfl
        rw [hs] at h
        cases hu : readUnary rest with
        | none => rw [hu] at h; exact (parseStep_false_ne arity count t _ _ _ suf h).elim
        | some q =>
          rw [hu] at h; dsimp only at h
          split at h
          · rename_i hv
            obtain ⟨mid, ps, t', hlen, hbs, ht', hend⟩ :=
              parseStep_sound_pend arity count done t pend q.2 suf h
            refine ⟨mid, .input ⟨q.1, hv⟩ :: ps, t', by simp [hlen], ?_, Nat.le_succ_of_le ht', hend⟩
            rw [readUnary_eq_append hu, hbs]; simp [encodeFormula]
          · exact (parseStep_false_ne arity count t _ _ _ suf h).elim
      | true =>
        obtain ⟨mid, ps, t', hlen, hbs, ht', hend⟩ :=
          parseStep_sound_pend arity count done t (pend + 1) rest suf h
        cases ps with
        | nil => simp at hlen
        | cons p0 ps =>
          refine ⟨mid, .neg p0 :: ps, t', by simpa using hlen, ?_, Nat.le_succ_of_le ht', hend⟩
          rw [hbs]; simp [encodeFormula]
    · have hs : parseStep arity count ⟨true, done + 1, pend + 1, true :: false :: c :: rest⟩ =
          match readUnary rest with
          | some (k, tail) => ⟨true, done + 1, pend + k, tail⟩
          | none => ⟨false, 0, 0, []⟩ := rfl
      rw [hs] at h
      cases hu : readUnary rest with
      | none => rw [hu] at h; exact (parseStep_false_ne arity count t _ _ _ suf h).elim
      | some q =>
        rw [hu] at h; dsimp only at h
        obtain ⟨mid, ps, t', hlen, hbs, ht', hend⟩ :=
          parseStep_sound_pend arity count done t (pend + q.1) q.2 suf h
        let chList := ps.take q.1
        let tailPs := ps.drop q.1
        have hchLen : chList.length = q.1 := by simp [chList, hlen]
        let ch : Fin q.1 → UnboundedFormula (Fin (arity + done)) :=
          fun i => chList[i.val]'(by rw [hchLen]; exact i.isLt)
        let node : UnboundedFormula (Fin (arity + done)) := if c then .any ch else .all ch
        have hchFlat : (List.finRange q.1).flatMap (fun i => encodeFormula (ch i)) =
            chList.flatMap encodeFormula := by
          have hof : List.ofFn ch = chList := by
            apply List.ext_getElem (by simp [hchLen])
            intro i _ _; simp [ch]
          rw [← hof, List.ofFn_eq_map, List.flatMap_map]
        have hnode : encodeFormula node =
            [true, false, c] ++ unary q.1 ++ chList.flatMap encodeFormula := by
          cases c <;> simp [node, encodeFormula, hchFlat]
        refine ⟨mid, node :: tailPs, t', by simp [tailPs, hlen], ?_, Nat.le_succ_of_le ht', hend⟩
        rw [readUnary_eq_append hu, hbs]
        conv_rhs => rw [show tailPs = tailPs from rfl]
        have hps : chList.flatMap encodeFormula ++ tailPs.flatMap encodeFormula =
            ps.flatMap encodeFormula := by
          rw [← List.flatMap_append, List.take_append_drop]
        simp [hnode, List.append_assoc, hps]

theorem parseStep_sound_circuit {arity count wire : Nat} (hw : wire < arity + count)
    {afterWire suf : List Bool}
    (h : (parseStep arity count)^[afterWire.length] ⟨true, 0, 0, afterWire⟩ = ⟨true, count, 0, suf⟩) :
    ∃ C : BooleanCircuit arity, C.gateCount = count ∧ C.output.val = wire ∧
      afterWire = encodeFields (fun i => encodeFormula (C.gate i)) ++ suf ∧
      readCircuit arity (unary count ++ unary wire ++ afterWire) = some (C, suf) := by
  have haux : ∀ (rem d t : Nat) (bs : List Bool),
      d + rem = count →
      (parseStep arity count)^[t] ⟨true, d, 0, bs⟩ = ⟨true, count, 0, suf⟩ →
      ∃ gs : (i : Fin rem) → UnboundedFormula (Fin (arity + d + i.val)),
        bs = encodeFields (fun i => encodeFormula (gs i)) ++ suf := by
    intro rem
    induction rem with
    | zero =>
      intro d t bs hd ht
      obtain rfl : d = count := by omega
      rw [Function.iterate_fixed (parseStep_fixed_done arity d bs)] at ht
      cases ht
      exact ⟨fun i => i.elim0, rfl⟩
    | succ rem ih =>
      intro d t bs hd ht
      cases t with
      | zero => cases ht; omega
      | succ t =>
        rw [Function.iterate_succ_apply] at ht
        have hs : parseStep arity count ⟨true, d, 0, bs⟩ = ⟨true, d + 1, 1, bs⟩ := by
          simp [parseStep, show d < count by omega]
        rw [hs] at ht
        obtain ⟨mid, ps, t', hlen, hbs, _, hend⟩ :=
          parseStep_sound_pend arity count d t 1 bs suf ht
        cases ps with
        | nil => simp at hlen
        | cons g0 ps =>
          cases ps with
          | cons _ _ => simp at hlen
          | nil =>
            obtain ⟨gt, hgt⟩ := ih (d + 1) t' mid (by omega) hend
            let gs' : (j : Fin (rem + 1)) → UnboundedFormula (Fin (arity + d + j.val))
              | ⟨0, _⟩ => g0
              | ⟨k + 1, hk⟩ => remapFormula (Fin.cast (by dsimp; omega)) (gt ⟨k, by omega⟩)
            refine ⟨gs', ?_⟩
            simp only [encodeFields, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
            rw [hbs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, hgt]
            congr 1; unfold encodeFields; congr 1
            apply List.flatMap_congr; intro i _
            rcases i with ⟨k, hk⟩
            exact (encodeFormula_remap_val (k := arity + d + (k + 1)) _ (gt ⟨k, hk⟩) (fun _ => rfl)).symm
  obtain ⟨gs, hgs⟩ := haux count 0 afterWire.length afterWire (Nat.zero_add count) h
  let C : BooleanCircuit arity :=
    ⟨count, fun i => remapFormula (Fin.cast (by omega)) (gs i), ⟨wire, hw⟩⟩
  have hfg : encodeFields (fun i => encodeFormula (C.gate i)) =
      encodeFields (fun i => encodeFormula (gs i)) := by
    unfold encodeFields
    apply List.flatMap_congr; intro i _
    exact encodeFormula_remap_val _ _ (fun _ => rfl)
  refine ⟨C, rfl, rfl, by rw [hfg]; exact hgs, ?_⟩
  have henc : unary count ++ unary wire ++ afterWire = encodeCircuit C ++ suf := by
    rw [hgs, ← hfg]; simp [encodeCircuit, C, List.append_assoc]
  rw [henc, readCircuit_encode]

theorem readCircuit_parse_iff (arity count wire : Nat) (afterWire suf : List Bool) :
    (∃ C : BooleanCircuit arity, readCircuit arity (unary count ++ unary wire ++ afterWire) = some (C, suf)) ↔
      wire < arity + count ∧
      (parseStep arity count)^[afterWire.length] ⟨true, 0, 0, afterWire⟩ = ⟨true, count, 0, suf⟩ := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨aw, haw, hp⟩ := readCircuit_parse_complete hC
    have h1 := congrArg readUnary haw
    simp only [List.append_assoc, readUnary_encode, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, h1r⟩ := h1
    have h2 := congrArg readUnary h1r
    simp only [readUnary_encode, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨hwo, rfl⟩ := h2
    exact ⟨hwo ▸ C.output.isLt, hp⟩
  · rintro ⟨hw, hp⟩
    obtain ⟨C, _, _, _, hC⟩ := parseStep_sound_circuit hw hp
    exact ⟨C, hC⟩

theorem encodeParseState_iter_le (arity count : Nat) (bs : List Bool) (i : Nat) :
    (encodeParseState ((parseStep arity count)^[i] ⟨true, 0, 0, bs⟩)).length ≤
      3 * count + bs.length + 3 := by
  have hstep : ∀ st : ParseState,
      (if (parseStep arity count st).ok then
        (parseStep arity count st).pending + (parseStep arity count st).rem.length +
          2 * (count - (parseStep arity count st).done) else 0) ≤
      (if st.ok then st.pending + st.rem.length + 2 * (count - st.done) else 0) ∧
      (parseStep arity count st).done ≤ max st.done count ∧
      ((parseStep arity count st).ok = false → (parseStep arity count st).done = 0 ∧
        (parseStep arity count st).pending = 0 ∧ (parseStep arity count st).rem = [] ∨ st.ok = false) := by
    intro ⟨ok, d, p, r⟩
    cases ok with
    | false => simp [parseStep]
    | true =>
      cases p with
      | zero =>
        by_cases h : d < count <;> simp [parseStep, h]; omega
      | succ p =>
        rcases r with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, rest⟩⟩⟩
        · simp [parseStep]
        · simp [parseStep]
        · simp [parseStep]
        · simp [parseStep]; omega
        · simp [parseStep]
        · cases c with
          | false =>
            have hs : parseStep arity count ⟨true, d, p + 1, false :: true :: false :: rest⟩ =
                match readUnary rest with
                | some (v, tail) => if v < arity + (d - 1) then ⟨true, d, p, tail⟩ else ⟨false, 0, 0, []⟩
                | none => ⟨false, 0, 0, []⟩ := rfl
            rw [hs]
            cases hu : readUnary rest with
            | none => simp
            | some q =>
              have h := readUnary_eq_append hu
              simp only; split <;> simp; (rw [h, List.length_append, unary_length]; omega)
          | true => simp [parseStep]; omega
        · simp [parseStep]
        · simp [parseStep]
        · have hs : parseStep arity count ⟨true, d, p + 1, true :: false :: c :: rest⟩ =
              match readUnary rest with
              | some (k, tail) => ⟨true, d, p + k, tail⟩
              | none => ⟨false, 0, 0, []⟩ := rfl
          rw [hs]
          cases hu : readUnary rest with
          | none => simp
          | some q =>
            have h := readUnary_eq_append hu
            simp only [List.length_cons, ↓reduceIte, add_le_add_iff_right, reduceCtorEq, false_implies, and_true]
            rw [h, List.length_append, unary_length]; omega
        · simp [parseStep]
        · simp [parseStep]
  have hinv : ∀ k,
      let st := (parseStep arity count)^[k] ⟨true, 0, 0, bs⟩
      (encodeParseState st).length ≤ 3 * count + bs.length + 3 ∧
      (if st.ok then st.pending + st.rem.length + 2 * (count - st.done) else 0) ≤ bs.length + 2 * count ∧
      st.done ≤ count ∧
      (st.ok = false → st.done = 0 ∧ st.pending = 0 ∧ st.rem = []) := by
    intro k
    induction k with
    | zero => simp [encodeParseState, unary_length]; omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (parseStep arity count)^[k] ⟨true, 0, 0, bs⟩
      obtain ⟨h1, h2, h3⟩ := hstep st
      obtain ⟨_, ih1, ih2, ih3⟩ := ih
      have hd : (parseStep arity count st).done ≤ count := by omega
      have hbad : (parseStep arity count st).ok = false →
          (parseStep arity count st).done = 0 ∧ (parseStep arity count st).pending = 0 ∧
          (parseStep arity count st).rem = [] := by
        intro hf; rcases h3 hf with h | h
        · exact h
        · obtain ⟨a, b, c⟩ := ih3 h
          have hst : st = ⟨false, 0, 0, []⟩ := by
            rcases st with ⟨ok, d, p, r⟩; simp only [ParseState.mk.injEq] at *; exact ⟨h, a, b, c⟩
          simp [hst, parseStep]
      refine ⟨?_, h1.trans ih1, hd, hbad⟩
      unfold encodeParseState
      simp only [List.length_cons, List.length_append, unary_length]
      cases hok : (parseStep arity count st).ok
      · obtain ⟨a, b, c⟩ := hbad hok; simp [a, b, c]
      · have hp : (parseStep arity count st).pending + (parseStep arity count st).rem.length +
            2 * (count - (parseStep arity count st).done) ≤ bs.length + 2 * count := by
          simpa [hok] using h1.trans ih1
        omega
  exact (hinv i).1

end NPOracle.ReverseGame
