import Theoretical.Reverse.ReverseGameR2Model
import Theoretical.Reverse.ReverseGameR1
import Theoretical.Games.Game
import Theoretical.Games.TwoProverGame

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate

/-! ### Encoding round-trip and basic `OptimalCount` properties -/

theorem readGame_encode (Γ : SuccinctTwoProverGame) : readGame (encodeGame Γ) = some Γ := by
  have hdec : ∀ {n : Nat} (cs : List (BooleanCircuit n)),
      decodeCircuitList n (cs.map encodeCircuit) = some cs := by
    intro n cs; induction cs with
    | nil => rfl
    | cons C cs ih =>
      simp only [List.map_cons, decodeCircuitList, decodeExactCircuit, bind]
      rw [← List.append_nil (encodeCircuit C), readCircuit_encode]
      simp [ih]
  rcases Γ with ⟨r, q₁, q₂, a₁, a₂, f₁, f₂, acc⟩
  unfold readGame encodeGame
  simp only [List.append_assoc, readUnary_encode, bind, Option.bind_some]
  have hft : ∀ {m : Nat} (g : Fin m → List Bool) (tail : List Bool),
      readFrameList m (frameTable (List.ofFn g) ++ tail) = some (List.ofFn g, tail) := by
    intro m g tail
    have := readFrameList_table (List.ofFn g) tail
    rwa [List.length_ofFn] at this
  rw [hft, Option.bind_some, hft, Option.bind_some]
  have hf1 : (List.ofFn fun i => encodeCircuit (f₁ i)) = (List.ofFn f₁).map encodeCircuit := by
    rw [List.map_ofFn]; rfl
  have hf2 : (List.ofFn fun j => encodeCircuit (f₂ j)) = (List.ofFn f₂).map encodeCircuit := by
    rw [List.map_ofFn]; rfl
  rw [hf1, hdec, Option.bind_some, hf2, hdec, Option.bind_some]
  unfold decodeExactCircuit
  rw [← List.append_nil (encodeCircuit acc), readCircuit_encode]
  simp only [bind, Option.bind_some, List.isEmpty_nil, ite_true, List.length_ofFn, dite_true,
    Option.some.injEq]
  congr <;> funext i <;> simp

namespace SuccinctTwoProverGame

theorem optCount_exists (Γ : SuccinctTwoProverGame) : ∃ v, Γ.OptimalCount v :=
  TwoProverGame.optimalCount_exists Γ.toGame

theorem optCount_spec (Γ : SuccinctTwoProverGame) : Γ.OptimalCount Γ.optCount := by
  unfold optCount; rw [dite_eq_left Γ.optCount_exists]; exact Classical.choose_spec Γ.optCount_exists

theorem optCount_unique (Γ : SuccinctTwoProverGame) {u v : Nat}
    (hu : Γ.OptimalCount u) (hv : Γ.OptimalCount v) : u = v := by
  obtain ⟨⟨s, rfl⟩, hup1⟩ := hu
  obtain ⟨⟨t, rfl⟩, hup2⟩ := hv
  exact Nat.le_antisymm (hup2 s) (hup1 t)

theorem optCount_le_two_pow (Γ : SuccinctTwoProverGame) {v : Nat} (hv : Γ.OptimalCount v) :
    v ≤ 2 ^ Γ.r := by
  classical
  obtain ⟨⟨s, rfl⟩, _⟩ := hv
  unfold TwoProverGame.acceptedCount eventCount
  simpa [Fintype.card_fin] using @Finset.card_filter_le _ Finset.univ
    (fun t : Fin (2 ^ Γ.r) => Γ.toGame.accept t (s.1 (Γ.toGame.question₁ t)) (s.2 (Γ.toGame.question₂ t)) = true)
    (fun _ => Classical.propDecidable _)

end SuccinctTwoProverGame

/-! ### Conflict game exact evaluation, repair, and optimality -/

theorem transcriptEq_iff {b : Nat} (u v : Transcript b) : transcriptEq u v = true ↔ u = v := by
  simp [transcriptEq, List.all_eq_true, funext_iff]

theorem validAgree_some_iff (G : SuccinctGraph) (a b : Option (Transcript G.addrBits))
    (u : Transcript G.addrBits) :
    validAgree G a b = some u ↔ a = some u ∧ b = some u ∧ G.isValid u = true := by
  cases a <;> cases b <;> simp [validAgree, transcriptEq_iff]
  constructor
  · rintro ⟨⟨rfl, hv⟩, rfl⟩; exact ⟨rfl, rfl, hv⟩
  · rintro ⟨rfl, rfl, hv⟩; exact ⟨⟨rfl, hv⟩, rfl⟩

theorem validAgree_isSome_iff (G : SuccinctGraph) (a b : Option (Transcript G.addrBits)) :
    (validAgree G a b).isSome = true ↔ ∃ u, a = some u ∧ b = some u ∧ G.isValid u = true := by
  cases h : validAgree G a b with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro u hu; rw [(validAgree_some_iff G a b u).mpr hu] at h; cases h
  | some u =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨u, (validAgree_some_iff G a b u).mp h⟩

theorem validConflict_symm (G : SuccinctGraph) (a b : Option (Transcript G.addrBits)) :
    validConflict G a b = validConflict G b a := by
  cases a with
  | none => cases b <;> rfl
  | some u => cases b with
    | none => rfl
    | some v =>
      dsimp only [validConflict]
      have heq : transcriptEq u v = transcriptEq v u := by
        apply Bool.eq_iff_iff.mpr; rw [transcriptEq_iff, transcriptEq_iff]; exact eq_comm
      rw [Bool.and_comm, heq, G.adj_symm]

private theorem encodeOption_decode {b : Nat} :
    ∃ (enc : Option (Transcript b) → Transcript (1 + b)) (dec : Transcript (1 + b) → Option (Transcript b)),
      (∀ x, dec (enc x) = x) ∧
      ∀ y : Transcript (1 + b),
        (dec y = none ↔ y ⟨0, by omega⟩ = false) ∧
        (∀ u, dec y = some u ↔ y ⟨0, by omega⟩ = true ∧ ∀ k : Fin b, y ⟨1 + k.val, by omega⟩ = u k) := by
  let enc : Option (Transcript b) → Transcript (1 + b) := fun x i =>
    match x with
    | none => false
    | some u => if h : i.val = 0 then true else u ⟨i.val - 1, by omega⟩
  let dec : Transcript (1 + b) → Option (Transcript b) := fun y =>
    if y ⟨0, by omega⟩ then some (fun k => y ⟨1 + k.val, by omega⟩) else none
  refine ⟨enc, dec, fun x => ?_, fun y => ⟨?_, fun u => ?_⟩⟩
  · cases x with
    | none => rfl
    | some u => simp only [enc, dec, ↓reduceDIte, ite_true, Option.some.injEq]; funext k; simp
  · dsimp only [dec]; by_cases h : y ⟨0, by omega⟩ = true
    · simp only [h, ↓reduceIte, reduceCtorEq, Bool.true_eq_false]
    · have hf : y 0 = false := Bool.eq_false_iff.mpr h
      change (if y 0 = true then _ else _) = none ↔ y 0 = false
      simp [hf]
  · dsimp only [dec]; by_cases h : y ⟨0, by omega⟩ = true
    · simp only [h, ↓reduceIte, Option.some.injEq, true_and, funext_iff]
    · simp only [h, ↓reduceIte, reduceCtorEq, false_and]

private theorem conflictAcceptFormula_eval (s b tot vu vv euv evu : Nat)
    (hdim : 2 * s + (1 + b) + (1 + b) ≤ tot)
    (hvu : vu < tot) (hvv : vv < tot) (heuv : euv < tot) (hevu : evu < tot)
    (val : Transcript tot) (G : SuccinctGraph) (hb : G.addrBits = b)
    (si sj : Transcript s) (a₁ u₀ : Bool) (u v : Transcript G.addrBits)
    (hsi : ∀ k : Fin s, val ⟨k.val, by omega⟩ = si k)
    (hsj : ∀ k : Fin s, val ⟨s + k.val, by omega⟩ = sj k)
    (ha1 : val ⟨2 * s, by omega⟩ = a₁)
    (hu : ∀ k : Fin b, val ⟨2 * s + 1 + k.val, by omega⟩ = u ⟨k.val, by omega⟩)
    (ha2 : val ⟨2 * s + 1 + b, by omega⟩ = u₀)
    (hv : ∀ k : Fin b, val ⟨2 * s + 2 + b + k.val, by omega⟩ = v ⟨k.val, by omega⟩)
    (h1 : val ⟨vu, hvu⟩ = G.isValid u) (h2 : val ⟨vv, hvv⟩ = G.isValid v)
    (h3 : val ⟨euv, heuv⟩ = G.edge.eval (joinPair u v))
    (h4 : val ⟨evu, hevu⟩ = G.edge.eval (joinPair v u)) :
    (conflictAcceptFormula s b tot vu vv euv evu hdim hvu hvv heuv hevu).eval val =
      let o₁ : Option (Transcript G.addrBits) := if a₁ then some u else none
      let o₂ : Option (Transcript G.addrBits) := if u₀ then some v else none
      if si = sj then (validAgree G o₁ o₂).isSome else !validConflict G o₁ o₂ := by
  subst hb
  unfold conflictAcceptFormula; dsimp only
  simp only [UnboundedFormula.eval_select, UnboundedFormula.eval_both, UnboundedFormula.eval_either,
    UnboundedFormula.eval_neg, UnboundedFormula.eval_input, UnboundedFormula.eval_literal,
    ha1, ha2, h1, h2, h3, h4]
  have hss : (formulaWordEq (fun k : Fin s => (.input ⟨k.val, by omega⟩ : UnboundedFormula (Fin tot)))
      (fun k => .input ⟨s + k.val, by omega⟩)).eval val = decide (si = sj) := by
    apply Bool.eq_iff_iff.mpr; simp [formulaWordEq_eval, hsi, hsj, funext_iff]
  have huv : (formulaWordEq (fun k : Fin G.addrBits => (.input ⟨2 * s + 1 + k.val, by omega⟩ : UnboundedFormula (Fin tot)))
      (fun k => .input ⟨2 * s + 2 + G.addrBits + k.val, by omega⟩)).eval val = transcriptEq u v := by
    apply Bool.eq_iff_iff.mpr; simp [formulaWordEq_eval, hu, hv, transcriptEq_iff, funext_iff]
  rw [hss, huv]
  by_cases hs : si = sj
  · simp only [hs, decide_true, ite_true]
    cases a₁ <;> cases u₀
    · rfl
    · rfl
    · rfl
    · simp only [ite_true, validAgree, Bool.true_and]
      by_cases hte : transcriptEq u v = true
      · have huv' := (transcriptEq_iff u v).mp hte; subst huv'
        rw [hte, Bool.true_and, Bool.and_self]; cases G.isValid u <;> rfl
      · simp [Bool.eq_false_iff.mpr hte]
  · simp only [hs, decide_false, Bool.false_eq_true, ite_false]
    cases a₁ <;> cases u₀ <;> simp [validConflict, SuccinctGraph.adj]
    cases G.isValid u <;> cases G.isValid v <;> cases transcriptEq u v <;>
      cases G.edge.eval (joinPair u v) <;> cases G.edge.eval (joinPair v u) <;> rfl

theorem compileConflictGame_accept_eval (G : SuccinctGraph) (s : Nat)
    (si sj : Transcript s) (x y : Transcript (1 + G.addrBits)) :
    (compileConflictGame G s).accept.eval (join3 (joinPair si sj) x y) =
      let o₁ : Option (Transcript G.addrBits) := if x ⟨0, by omega⟩ then some (fun k => x ⟨1 + k.val, by omega⟩) else none
      let o₂ : Option (Transcript G.addrBits) := if y ⟨0, by omega⟩ then some (fun k => y ⟨1 + k.val, by omega⟩) else none
      if si = sj then (validAgree G o₁ o₂).isSome else !validConflict G o₁ o₂ := by
  let b := G.addrBits
  let n := 2 * s + (1 + b) + (1 + b)
  let inp := join3 (joinPair si sj) x y
  let u : Transcript G.addrBits := fun k => x ⟨1 + k.val, by omega⟩
  let v : Transcript G.addrBits := fun k => y ⟨1 + k.val, by omega⟩
  let B0 := CircuitBody.empty n
  let argU : Fin b → Fin (n + B0.gateCount) := fun k => ⟨2 * s + 1 + k.val, by simp [B0, n]; omega⟩
  let B1 := B0.embed G.valid argU
  let argV : Fin b → Fin (n + B1.gateCount) := fun k => ⟨2 * s + 2 + b + k.val, by simp [B1, B0, n]; omega⟩
  let B2 := B1.embed G.valid argV
  let argUV : Fin (2 * b) → Fin (n + B2.gateCount) := fun k =>
    ⟨if k.val < b then 2 * s + 1 + k.val else 2 * s + 2 + b + (k.val - b), by simp [B2, B1, B0, n]; split <;> omega⟩
  let B3 := B2.embed G.edge argUV
  let argVU : Fin (2 * b) → Fin (n + B3.gateCount) := fun k =>
    ⟨if k.val < b then 2 * s + 2 + b + k.val else 2 * s + 1 + (k.val - b), by simp [B3, B2, B1, B0, n]; split <;> omega⟩
  let B4 := B3.embed G.edge argVU
  have h1o : ∀ k hk hk0, B1.evalAll inp ⟨k, hk⟩ = inp ⟨k, hk0⟩ := fun k _ hk0 => B0.embed_eval_old G.valid argU inp ⟨k, hk0⟩
  have h2o : ∀ k hk hk1, B2.evalAll inp ⟨k, hk⟩ = B1.evalAll inp ⟨k, hk1⟩ := fun k _ hk1 => B1.embed_eval_old G.valid argV inp ⟨k, hk1⟩
  have h3o : ∀ k hk hk2, B3.evalAll inp ⟨k, hk⟩ = B2.evalAll inp ⟨k, hk2⟩ := fun k _ hk2 => B2.embed_eval_old G.edge argUV inp ⟨k, hk2⟩
  have h4o : ∀ k hk hk3, B4.evalAll inp ⟨k, hk⟩ = B3.evalAll inp ⟨k, hk3⟩ := fun k _ hk3 => B3.embed_eval_old G.edge argVU inp ⟨k, hk3⟩
  have hin : ∀ k hk hkn, B4.evalAll inp ⟨k, hk⟩ = inp ⟨k, hkn⟩ := fun k hk hkn => by
    rw [h4o k hk (by dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; omega),
        h3o k _ (by dsimp [B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; omega),
        h2o k _ (by dsimp [B1, B0, CircuitBody.embed, CircuitBody.empty]; omega), h1o k _ hkn]
  have hxu : ∀ k : Fin b, inp ⟨2 * s + 1 + k.val, by omega⟩ = u k := fun k => by
    simp only [inp, join3, show ¬ 2 * s + 1 + k.val < 2 * s by omega,
      show 2 * s + 1 + k.val < 2 * s + (1 + G.addrBits) by dsimp [b] at *; omega, dite_false, dite_true, u]
    exact congrArg x (Fin.ext (by dsimp; omega))
  have hyv : ∀ k : Fin b, inp ⟨2 * s + 2 + b + k.val, by omega⟩ = v k := fun k => by
    simp only [inp, join3, show ¬ 2 * s + 2 + b + k.val < 2 * s by omega,
      show ¬ 2 * s + 2 + b + k.val < 2 * s + (1 + G.addrBits) by dsimp [b]; omega, dite_false, v]
    exact congrArg y (Fin.ext (by dsimp only [b]; omega))
  unfold compileConflictGame; dsimp only
  rw [CircuitBody.finish_eval, CircuitBody.push_eval_last]
  refine conflictAcceptFormula_eval s b (n + B4.gateCount) _ _ _ _ _ _ _ _ _ (B4.evalAll inp) G rfl
    si sj (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) u v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; rw [hin _ _ (by omega)]
    simp [inp, join3, joinPair, show k.val < 2 * s by omega]
  · intro k; rw [hin _ _ (by omega)]
    simp only [inp, join3, joinPair, show s + k.val < 2 * s by omega,
      show ¬ s + k.val < s by omega, dite_true, dite_false]
    exact congrArg sj (Fin.ext (by dsimp; omega))
  · rw [hin _ _ (by omega)]
    simp only [inp, join3, show ¬ 2 * s < 2 * s by omega, show 2 * s < 2 * s + (1 + G.addrBits) by omega,
      dite_false, dite_true]
    exact congrArg x (Fin.ext (Nat.sub_self (2 * s)))
  · intro k; rw [hin _ _ (by omega)]; exact hxu k
  · rw [hin _ _ (by omega)]
    simp only [inp, join3, show ¬ 2 * s + 1 + b < 2 * s by omega,
      show ¬ 2 * s + 1 + b < 2 * s + (1 + G.addrBits) by dsimp [b]; omega, dite_false]
    exact congrArg y (Fin.ext (by dsimp only [b]; omega))
  · intro k; rw [hin _ _ (by omega)]; exact hyv k
  · let hvx := B0.embedOut G.valid argU
    rw [h4o hvx.val _ (by have := hvx.isLt; dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega),
        h3o hvx.val _ (by have := hvx.isLt; dsimp [B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega),
        h2o hvx.val _ hvx.isLt, B0.embed_eval_out G.valid argU inp]
    congr 1; funext k; exact hxu k
  · let hvy := B1.embedOut G.valid argV
    rw [h4o hvy.val _ (by have := hvy.isLt; dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega),
        h3o hvy.val _ hvy.isLt, B1.embed_eval_out G.valid argV inp]
    congr 1; funext k; rw [h1o _ _ (by omega)]; exact hyv k
  · let he := B2.embedOut G.edge argUV
    rw [h4o he.val _ he.isLt, B2.embed_eval_out G.edge argUV inp]
    congr 1; funext k
    rw [h2o _ _ (by dsimp [argUV, B1, B0, CircuitBody.embed, CircuitBody.empty]; split <;> omega),
        h1o _ _ (by split <;> omega)]
    by_cases hk : k.val < b
    · have hg : (⟨(argUV k).val, by dsimp [argUV, n]; split <;> omega⟩ : Fin (2 * s + (1 + b) + (1 + b))) =
          ⟨2 * s + 1 + k.val, by omega⟩ := Fin.ext (by simp [argUV, hk])
      rw [hg, hxu ⟨k.val, hk⟩]; simp [joinPair, show k.val < G.addrBits from hk]
    · have hg : (⟨(argUV k).val, by dsimp [argUV, n]; split <;> omega⟩ : Fin (2 * s + (1 + b) + (1 + b))) =
          ⟨2 * s + 2 + b + (k.val - b), by omega⟩ := Fin.ext (by simp [argUV, hk])
      rw [hg, hyv ⟨k.val - b, by omega⟩]; simp only [joinPair, show ¬ k.val < G.addrBits from hk, dite_false]; rfl
  · rw [B3.embed_eval_out G.edge argVU inp]
    congr 1; funext k
    rw [h3o _ _ (by dsimp [argVU, B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; split <;> omega),
        h2o _ _ (by dsimp [argVU, B1, B0, CircuitBody.embed, CircuitBody.empty]; split <;> omega),
        h1o _ _ (by split <;> omega)]
    by_cases hk : k.val < b
    · have hg : (⟨(argVU k).val, by dsimp [argVU, n]; split <;> omega⟩ : Fin (2 * s + (1 + b) + (1 + b))) =
          ⟨2 * s + 2 + b + k.val, by omega⟩ := Fin.ext (by simp [argVU, hk])
      rw [hg, hyv ⟨k.val, hk⟩]; simp [joinPair, show k.val < G.addrBits from hk]
    · have hg : (⟨(argVU k).val, by dsimp [argVU, n]; split <;> omega⟩ : Fin (2 * s + (1 + b) + (1 + b))) =
          ⟨2 * s + 1 + (k.val - b), by omega⟩ := Fin.ext (by simp [argVU, hk])
      rw [hg, hxu ⟨k.val - b, by omega⟩]; simp only [joinPair, show ¬ k.val < G.addrBits from hk, dite_false]; rfl

/-! ### Deterministic strategy-repair correctness and resource bounds -/

private theorem total_eq_sum {N : Nat} (f : Fin N → Nat) :
    total f = ((List.finRange N).map f).sum := by
  unfold total
  suffices ∀ (xs : List (Fin N)) (acc : Nat), xs.foldl (fun a i => a + f i) acc = acc + (xs.map f).sum by
    simp
  intro xs; induction xs with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp [ih, Nat.add_assoc]

theorem repair_identity (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits) :
    succinctAcceptCount G p q + succinctOffDiagRejects G p q = N * (N - 1) + succinctDiagCount G p q := by
  have hrow : ∀ i : Fin N,
      total (fun j => if succinctGameAccepts G p q i j then 1 else 0) +
        total (fun j => if i ≠ j ∧ validConflict G (p i) (q j) = true then 1 else 0) =
      (N - 1) + (if (validAgree G (p i) (q i)).isSome then 1 else 0) := by
    intro i
    have hbase : total (fun j : Fin N => indicator (i ≠ j) 1) +
        total (fun j : Fin N => indicator (j = i) 1) = N := by
      rw [← total_add]
      have : (fun j : Fin N => indicator (i ≠ j) 1 + indicator (j = i) 1) = fun _ => 1 := by
        funext j; by_cases h : j = i <;> simp [indicator, h, Ne.symm]
      rw [this, total_const, Nat.mul_one]
    rw [total_single] at hbase
    have h1 : N - 1 = total (fun j : Fin N => indicator (i ≠ j) 1) := by omega
    rw [h1, ← total_single i (if (validAgree G (p i) (q i)).isSome then 1 else 0),
        ← total_add, ← total_add]
    congr 1; funext j
    by_cases hij : i = j
    · subst hij; simp [succinctGameAccepts, indicator]
    · cases hc : validConflict G (p i) (q j) <;> simp [succinctGameAccepts, indicator, hij, Ne.symm hij, hc]
  have ht := congrArg total (funext hrow)
  rw [total_add, total_add, total_const] at ht
  exact ht

theorem repairKeepSlot_iff (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits) (i : Fin N) :
    repairKeepSlot G p q i = true ↔
      ∃ u, validAgree G (p i) (q i) = some u ∧
        ∀ j : Fin N, j < i → ∀ w, validAgree G (p j) (q j) = some w → u ≠ w ∧ G.adj u w = false := by
  unfold repairKeepSlot
  cases hi : validAgree G (p i) (q i) with
  | none => simp
  | some u =>
    simp only [Option.some.injEq, List.all_eq_true, List.mem_finRange, forall_const, exists_eq_left']
    constructor
    · intro h j hji w hj
      have := h ⟨j.val, hji⟩
      simp only [hj, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, transcriptEq_iff] at this
      exact ⟨this.1, Bool.eq_false_iff.mpr this.2⟩
    · intro h j
      cases hj : validAgree G (p ⟨j.val, j.isLt.trans i.isLt⟩) (q ⟨j.val, j.isLt.trans i.isLt⟩) with
      | none => rfl
      | some w =>
        obtain ⟨hne, ha⟩ := h ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt w hj
        have hte : transcriptEq u w = false := Bool.eq_false_iff.mpr fun ht => hne ((transcriptEq_iff u w).mp ht)
        simp [hte, ha]

theorem repairVertices_spec (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits) :
    (∀ u ∈ repairVertices G p q, G.isValid u = true) ∧
    (repairVertices G p q).Pairwise (fun u v => u ≠ v ∧ G.adj u v = false) ∧
    G.IsIndepSet (repairVertices G p q).toFinset ∧
    (repairVertices G p q).toFinset.card = (repairVertices G p q).length := by
  have hval : ∀ i u, repairStrategy G p q i = some u → G.isValid u = true ∧ validAgree G (p i) (q i) = some u := by
    intro i u h; unfold repairStrategy at h
    cases hk : repairKeepSlot G p q i <;> simp [hk] at h
    exact ⟨((validAgree_some_iff G _ _ u).mp h).2.2, h⟩
  have hv : ∀ u ∈ repairVertices G p q, G.isValid u = true := by
    intro u hu; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hu; exact (hval i u hi).1
  have hpw : (repairVertices G p q).Pairwise (fun u v => u ≠ v ∧ G.adj u v = false) := by
    apply List.pairwise_filterMap.mpr
    apply (List.pairwise_lt_finRange N).imp
    intro i j hij u hu v hv'
    have hkj : repairKeepSlot G p q j = true := by
      unfold repairStrategy at hv'; cases hk : repairKeepSlot G p q j <;> simp_all
    obtain ⟨v', hv1, hall⟩ := (repairKeepSlot_iff G p q j).mp hkj
    have hv2 := (hval j v hv').2
    rw [hv2, Option.some.injEq] at hv1; subst hv1
    obtain ⟨hne, hadj⟩ := hall i hij u (hval i u hu).2
    exact ⟨Ne.symm hne, by rwa [G.adj_symm]⟩
  have hnd : (repairVertices G p q).Nodup := hpw.imp fun h => h.1
  refine ⟨hv, hpw, ⟨fun u hu => hv u (List.mem_toFinset.mp hu), fun u hu v hv' hne => ?_⟩,
    List.toFinset_card_of_nodup hnd⟩
  have hu' := List.mem_toFinset.mp hu
  have hv'' := List.mem_toFinset.mp hv'
  rcases List.getElem_of_mem hu' with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hv'' with ⟨j, hj, rfl⟩
  have hpw' := List.pairwise_iff_getElem.mp hpw
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact (hpw' i j hi hj h).2
  · exact absurd rfl hne
  · rw [G.adj_symm]; exact (hpw' j i hj hi h).2

theorem repair_edge_bound (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits) :
    2 * succinctDiagCount G p q ≤ 2 * (repairVertices G p q).length + succinctOffDiagRejects G p q := by
  have hlen : (repairVertices G p q).length = total fun i => if repairKeepSlot G p q i then 1 else 0 := by
    rw [total_eq_sum]; unfold repairVertices
    suffices ∀ xs : List (Fin N), (xs.filterMap (repairStrategy G p q)).length =
        (xs.map fun i => if repairKeepSlot G p q i then 1 else 0).sum from this _
    intro xs; induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases hk : repairKeepSlot G p q i with
      | false =>
        simp only [hk, Bool.false_eq_true, ↓reduceIte, repairStrategy, Nat.zero_add]
        exact ih
      | true =>
        obtain ⟨u, hu, _⟩ := (repairKeepSlot_iff G p q i).mp hk
        simp only [hk, ↓reduceIte, repairStrategy, hu, List.length_cons, Nat.add_comm 1]
        omega
  have hcharge : ∀ (ch : Fin N → Fin N → Nat),
      (∀ i j u w, j < i → validAgree G (p i) (q i) = some u → validAgree G (p j) (q j) = some w →
        (u = w ∨ G.adj u w = true) → 1 ≤ ch i j) →
      succinctDiagCount G p q ≤ (repairVertices G p q).length + total (fun i => total (ch i)) := by
    intro ch hch
    rw [hlen]; unfold succinctDiagCount; rw [← total_add]
    apply total_le; intro i
    cases hi : validAgree G (p i) (q i) with
    | none => simp
    | some u =>
      simp only [Option.isSome_some, ite_true]
      cases hk : repairKeepSlot G p q i with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        have hnot : ¬ ∀ j : Fin N, j < i → ∀ w, validAgree G (p j) (q j) = some w → u ≠ w ∧ G.adj u w = false := by
          intro hall; exact Bool.noConfusion (hk.symm.trans ((repairKeepSlot_iff G p q i).mpr ⟨u, hi, hall⟩))
        push Not at hnot
        obtain ⟨j, hji, w, hj, hbad⟩ := hnot
        have hconf : u = w ∨ G.adj u w = true := by
          by_cases he : u = w
          · exact Or.inl he
          · exact Or.inr (Bool.eq_true_of_not_eq_false (hbad he))
        exact (hch i j u w hji hi hj hconf).trans (term_le_total (ch i) j)
  let row (i j : Fin N) := indicator (j < i ∧ validConflict G (p i) (q j) = true) 1
  let col (i j : Fin N) := indicator (j < i ∧ validConflict G (p j) (q i) = true) 1
  have hvc : ∀ a b, validConflict G (some a) (some b) = true ↔
      !(G.isValid a && G.isValid b) = true ∨ (a = b ∨ G.adj a b = true) := by
    intro a b; simp [validConflict, transcriptEq_iff, Bool.or_eq_true, or_assoc]
  have hr := hcharge row fun i j u w hji hi hj hconf => by
    obtain ⟨hpi, _, _⟩ := (validAgree_some_iff G _ _ u).mp hi
    obtain ⟨_, hqj, _⟩ := (validAgree_some_iff G _ _ w).mp hj
    have hc : validConflict G (p i) (q j) = true := by rw [hpi, hqj, hvc]; exact Or.inr hconf
    change 1 ≤ indicator (j < i ∧ validConflict G (p i) (q j) = true) 1
    rw [indicator_true ⟨hji, hc⟩]
  have hc := hcharge col fun i j u w hji hi hj hconf => by
    obtain ⟨_, hqi, _⟩ := (validAgree_some_iff G _ _ u).mp hi
    obtain ⟨hpj, _, _⟩ := (validAgree_some_iff G _ _ w).mp hj
    have hconf' : w = u ∨ G.adj w u = true := hconf.imp Eq.symm (by rw [G.adj_symm]; exact id)
    have hc' : validConflict G (p j) (q i) = true := by rw [hpj, hqi, hvc]; exact Or.inr hconf'
    change 1 ≤ indicator (j < i ∧ validConflict G (p j) (q i) = true) 1
    rw [indicator_true ⟨hji, hc'⟩]
  have hf : succinctOffDiagRejects G p q = total (fun i => total (row i)) + total (fun i => total (col i)) := by
    rw [total_swap col, ← total_add]; unfold succinctOffDiagRejects
    congr 1; funext i; rw [← total_add]; congr 1; funext j
    by_cases h0 : i = j
    · subst h0; simp [row, col, indicator]
    · by_cases h1 : i < j
      · have h2 : ¬ j < i := by omega
        by_cases hcf : validConflict G (p i) (q j) = true <;> simp [row, col, indicator, h0, h1, h2, hcf]
      · have h2 : j < i := by omega
        by_cases hcf : validConflict G (p i) (q j) = true <;> simp [row, col, indicator, h0, h1, h2, hcf]
  omega

theorem repairStrategies_correct (G : SuccinctGraph) {N α : Nat} (hα : G.IsAlpha α)
    (p q : SuccinctStrategy N G.addrBits) :
    let M := min N α
    let acc := succinctAcceptCount G p q
    let f := succinctOffDiagRejects G p q
    let D := N * (N - 1) + M - acc
    let I := repairVertices G p q
    acc ≤ N * (N - 1) + M ∧
    f ≤ 2 * D ∧
    M ≤ I.length + D ∧
    (D = 0 → f = 0 ∧ I.length = M ∧ ∀ i u, validAgree G (p i) (q i) = some u → u ∈ I) := by
  intro M acc f D I
  have hid := repair_identity G p q
  have heb := repair_edge_bound G p q
  obtain ⟨_, _, hind, hcard⟩ := repairVertices_spec G p q
  have hIleα : I.length ≤ α := hcard ▸ hα.2 I.toFinset hind
  have hIleN : I.length ≤ N :=
    (List.length_filterMap_le (repairStrategy G p q) (List.finRange N)).trans_eq List.length_finRange
  have hIleM : I.length ≤ M := Nat.le_min.mpr ⟨hIleN, hIleα⟩
  have hacc : acc ≤ N * (N - 1) + M := by dsimp only [acc, f, I] at hid heb hIleM ⊢; omega
  refine ⟨hacc, by dsimp only [acc, f, D, I] at hid heb hIleM ⊢; omega,
    by dsimp only [acc, f, D, I] at hid heb hIleM ⊢; omega, fun hD => ?_⟩
  have hf0 : f = 0 := by dsimp only [acc, f, D, I] at hid heb hIleM hD ⊢; omega
  have hIM : I.length = M := by dsimp only [acc, f, D, I] at hid heb hIleM hD ⊢; omega
  have hcM : succinctDiagCount G p q = M := by dsimp only [acc, f, D, I] at hid heb hIleM hD ⊢; omega
  refine ⟨hf0, hIM, fun i u hi => ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨i, List.mem_finRange i, ?_⟩
  unfold repairStrategy
  have hkeep : repairKeepSlot G p q i = true := by
    apply (repairKeepSlot_iff G p q i).mpr
    refine ⟨u, hi, fun j hji w hj => ?_⟩
    obtain ⟨hpi, _, _⟩ := (validAgree_some_iff G _ _ u).mp hi
    obtain ⟨_, hqj, _⟩ := (validAgree_some_iff G _ _ w).mp hj
    have hno : validConflict G (p i) (q j) = false := by
      by_contra hc
      have hct : validConflict G (p i) (q j) = true := Bool.eq_true_of_not_eq_false hc
      have h1 : 1 ≤ total (fun j' => if i ≠ j' ∧ validConflict G (p i) (q j') = true then 1 else 0) := by
        simpa [show i ≠ j from Fin.ne_of_gt hji, hct] using
          term_le_total (fun j' => if i ≠ j' ∧ validConflict G (p i) (q j') = true then 1 else 0) j
      have h2 := h1.trans (term_le_total
        (fun i' => total (fun j' => if i' ≠ j' ∧ validConflict G (p i') (q j') = true then 1 else 0)) i)
      change 1 ≤ f at h2; omega
    rw [hpi, hqj] at hno; dsimp only [validConflict] at hno
    have hboth : transcriptEq u w = false ∧ G.adj u w = false := by
      cases h1 : transcriptEq u w <;> cases h2 : G.adj u w <;> simp_all
    exact ⟨fun ht => Bool.false_ne_true (hboth.1.symm.trans ((transcriptEq_iff u w).mpr ht)), hboth.2⟩
  simp [hkeep, hi]

theorem compileConflictGame_optimal (G : SuccinctGraph) (s : Nat) {α : Nat} (hα : G.IsAlpha α) :
    (compileConflictGame G s).OptimalCount (2 ^ s * (2 ^ s - 1) + min (2 ^ s) α) := by
  classical
  let N := 2 ^ s
  let M := min N α
  obtain ⟨enc, dec, hdec_enc, hdec_spec⟩ := encodeOption_decode (b := G.addrBits)
  let pairToTape : Fin N × Fin N → Fin (2 ^ (2 * s)) := fun ⟨i, j⟩ =>
    ⟨i.val * N + j.val, by
      have hi := i.isLt; have hj := j.isLt
      have hpow : 2 ^ (2 * s) = N * N := by dsimp [N]; rw [Nat.two_mul, Nat.pow_add]
      rw [hpow]; nlinarith⟩
  let tapeToPair : Fin (2 ^ (2 * s)) → Fin N × Fin N := fun t =>
    (⟨t.val / N, Nat.div_lt_of_lt_mul (by
      have hpow : 2 ^ (2 * s) = N * N := by dsimp [N]; rw [Nat.two_mul, Nat.pow_add]
      exact hpow ▸ t.isLt)⟩,
     ⟨t.val % N, Nat.mod_lt _ (Nat.two_pow_pos s)⟩)
  have hbt : ∀ t : Fin (2 ^ (2 * s)),
      binaryTranscript (2 * s) t.val =
        joinPair (binaryTranscript s (tapeToPair t).1.val) (binaryTranscript s (tapeToPair t).2.val) := by
    intro t
    have hbt_cast : ∀ {a b : Nat} (h : a = b) (x : Nat) (i : Fin a),
        binaryTranscript a x i = binaryTranscript b x ⟨i.val, h ▸ i.isLt⟩ := by
      rintro _ _ rfl _ _; rfl
    have hsplit : ∀ (m k : Nat) (x : Nat) (idx : Fin (m + k)),
        binaryTranscript (m + k) x idx =
          if h : idx.val < m then binaryTranscript m (x / 2 ^ k) ⟨idx.val, h⟩
          else binaryTranscript k (x % 2 ^ k) ⟨idx.val - m, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro k x idx
        simp only [Nat.not_lt_zero, dite_false, Nat.sub_zero]
        have hmod : ∀ (k x : Nat), binaryTranscript k (x % 2 ^ k) = binaryTranscript k x := by
          intro k; induction k with
          | zero => intro _; funext i; exact i.elim0
          | succ k ihk =>
            intro x; funext i; cases i using Fin.cases with
            | zero => simp [binaryTranscript]
            | succ j =>
              simp only [binaryTranscript, Fin.cases_succ]
              have hd : 2 ^ k ∣ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _
              rw [← ihk (x % 2 ^ (k + 1)), Nat.mod_mod_of_dvd _ hd, ihk]
        exact (hbt_cast (Nat.zero_add k) x idx).trans (by rw [hmod])
      | succ m ihm =>
        intro k x idx
        rw [hbt_cast (Nat.succ_add m k) x idx]
        by_cases h0 : idx.val = 0
        · have heq : (⟨idx.val, by omega⟩ : Fin (m + k + 1)) = 0 := Fin.ext h0
          rw [heq]; simp only [h0, Nat.succ_pos, dite_true, binaryTranscript]
          change decide (2 ^ (m + k) ≤ x % 2 ^ (m + k + 1)) =
            Fin.cases (decide (2 ^ m ≤ x / 2 ^ k % 2 ^ (m + 1))) (binaryTranscript m (x / 2 ^ k)) 0
          rw [Fin.cases_zero]
          have hpow : 2 ^ (m + k + 1) = 2 ^ k * 2 ^ (m + 1) := by rw [← Nat.pow_add]; congr 1; omega
          have hpow2 : 2 ^ (m + k) = 2 ^ k * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
          have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
          rw [hpow, hpow2, Nat.mod_mul, Nat.add_comm]
          have hrem : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ hkpos
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · intro h; nlinarith
          · intro h; exact le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)
        · let j : Fin (m + k) := ⟨idx.val - 1, by omega⟩
          have heq : (⟨idx.val, by omega⟩ : Fin (m + k + 1)) = j.succ := Fin.ext (by dsimp [j]; omega)
          rw [heq]; simp only [binaryTranscript, Fin.cases_succ]
          rw [ihm k x j]
          by_cases hj : j.val < m
          · have hi : idx.val < m + 1 := by dsimp [j] at hj; omega
            have hidx : (⟨idx.val, hi⟩ : Fin (m + 1)) = (⟨j.val, hj⟩ : Fin m).succ := Fin.ext (by dsimp [j]; omega)
            simp only [hj, dite_true, hi, hidx, Fin.cases_succ]
          · have hi : ¬ idx.val < m + 1 := by dsimp [j] at hj; omega
            simp only [hj, dite_false, hi]
            exact congrArg (binaryTranscript k (x % 2 ^ k)) (Fin.ext (by dsimp [j]; omega))
    funext idx
    dsimp [tapeToPair, joinPair, N]
    rw [hbt_cast (Nat.two_mul s) t.val idx, hsplit s s t.val ⟨idx.val, by omega⟩]
  have hacc_eq : ∀ (σ : TwoProverGame.Strategies (Transcript s) (Transcript s) (Transcript (1 + G.addrBits)) (Transcript (1 + G.addrBits))),
      (compileConflictGame G s).toGame.acceptedCount σ =
        succinctAcceptCount G (N := N) (fun i => dec (σ.1 (binaryTranscript s i.val)))
          (fun j => dec (σ.2 (binaryTranscript s j.val))) := by
    intro σ
    let p : SuccinctStrategy N G.addrBits := fun i => dec (σ.1 (binaryTranscript s i.val))
    let q : SuccinctStrategy N G.addrBits := fun j => dec (σ.2 (binaryTranscript s j.val))
    have hpt : ∀ t : Fin (2 ^ (2 * s)),
        (compileConflictGame G s).toGame.accept t
          (σ.1 ((compileConflictGame G s).toGame.question₁ t))
          (σ.2 ((compileConflictGame G s).toGame.question₂ t)) =
        succinctGameAccepts G p q (tapeToPair t).1 (tapeToPair t).2 := by
      intro t
      have hq1 : (compileConflictGame G s).toGame.question₁ t = binaryTranscript s (tapeToPair t).1.val := by
        funext k; simp only [SuccinctTwoProverGame.toGame, compileConflictGame, BooleanCircuit.eval_projection,
          hbt t, joinPair, show k.val < s from k.isLt, dite_true]; rfl
      have hq2 : (compileConflictGame G s).toGame.question₂ t = binaryTranscript s (tapeToPair t).2.val := by
        funext k; simp only [SuccinctTwoProverGame.toGame, compileConflictGame, BooleanCircuit.eval_projection,
          hbt t, joinPair, show ¬ s + k.val < s by omega, dite_false]
        exact congrArg (binaryTranscript s (tapeToPair t).2.val) (Fin.ext (by dsimp; omega))
      rw [hq1, hq2]
      change (compileConflictGame G s).accept.eval (join3 (binaryTranscript (2 * s) t.val) _ _) = _
      rw [hbt t, compileConflictGame_accept_eval]
      have hd1 : (if σ.1 (binaryTranscript s (tapeToPair t).1.val) ⟨0, by omega⟩ then
          some (fun k => σ.1 (binaryTranscript s (tapeToPair t).1.val) ⟨1 + k.val, by omega⟩) else none) =
          p (tapeToPair t).1 := by
        cases hy : σ.1 (binaryTranscript s (tapeToPair t).1.val) ⟨0, by omega⟩
        · exact ((hdec_spec _).1.mpr hy).symm
        · exact ((hdec_spec _).2 _ |>.mpr ⟨hy, fun _ => rfl⟩).symm
      have hd2 : (if σ.2 (binaryTranscript s (tapeToPair t).2.val) ⟨0, by omega⟩ then
          some (fun k => σ.2 (binaryTranscript s (tapeToPair t).2.val) ⟨1 + k.val, by omega⟩) else none) =
          q (tapeToPair t).2 := by
        cases hy : σ.2 (binaryTranscript s (tapeToPair t).2.val) ⟨0, by omega⟩
        · exact ((hdec_spec _).1.mpr hy).symm
        · exact ((hdec_spec _).2 _ |>.mpr ⟨hy, fun _ => rfl⟩).symm
      have hbv : ∀ x < N, binaryValue (binaryTranscript s x) = x := fun x hx =>
        (binaryValue_encode s x).trans (Nat.mod_eq_of_lt hx)
      have hbij : binaryTranscript s (tapeToPair t).1.val = binaryTranscript s (tapeToPair t).2.val ↔
          (tapeToPair t).1 = (tapeToPair t).2 := by
        constructor
        · intro he; apply Fin.ext
          have := congrArg binaryValue he
          rwa [hbv _ (tapeToPair t).1.isLt, hbv _ (tapeToPair t).2.isLt] at this
        · intro he; rw [he]
      rw [hd1, hd2]; unfold succinctGameAccepts
      by_cases he : (tapeToPair t).1 = (tapeToPair t).2
      · simp [he]
      · simp [he, mt hbij.mp he]
    unfold TwoProverGame.acceptedCount eventCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hsum1 : ∀ f : Fin N × Fin N → Nat, (∑ t : Fin (2 ^ (2 * s)), f (tapeToPair t)) =
        ∑ i : Fin N, ∑ j : Fin N, f (i, j) := by
      intro f
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv ⟨tapeToPair, pairToTape, fun t => ?_, fun ⟨i, j⟩ => ?_⟩ _ _ (fun _ => rfl)
      · apply Fin.ext; dsimp [tapeToPair, pairToTape]; rw [Nat.mul_comm, Nat.div_add_mod]
      · ext
        · dsimp [tapeToPair, pairToTape]; rw [Nat.mul_comm i.val N, Nat.mul_add_div (Nat.two_pow_pos s), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        · dsimp [tapeToPair, pairToTape]; rw [Nat.mul_comm i.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    refine (Finset.sum_congr rfl fun t _ => by simp only [hpt t]).trans
      ((hsum1 fun ij => if succinctGameAccepts G p q ij.1 ij.2 = true then 1 else 0).trans ?_)
    unfold succinctAcceptCount
    rw [total_eq_sum, Fin.sum_univ_def]
    exact congrArg List.sum (List.map_congr_left fun i _ => (Fin.sum_univ_def _).symm.trans (total_eq_sum _).symm)
  constructor
  · obtain ⟨S, ⟨hSv, hSa⟩, hSc⟩ := hα.1
    let xs := S.toList
    have hxlen : xs.length = α := by simp [xs, hSc]
    have hxnd : xs.Nodup := S.nodup_toList
    let σ₁ : Transcript s → Transcript (1 + G.addrBits) := fun q => enc (xs[binaryValue q]?)
    refine ⟨(σ₁, σ₁), ?_⟩
    refine (hacc_eq (σ₁, σ₁)).trans ?_
    let p : SuccinctStrategy N G.addrBits := fun i => xs[i.val]?
    have hpe : (fun i : Fin N => dec (σ₁ (binaryTranscript s i.val))) = p := by
      funext i; dsimp [σ₁, p]; rw [hdec_enc, binaryValue_encode, Nat.mod_eq_of_lt i.isLt]
    rw [hpe]
    have hid := repair_identity G p p
    have hf0 : succinctOffDiagRejects G p p = 0 := by
      unfold succinctOffDiagRejects; rw [total_eq_sum]; apply List.sum_eq_zero
      intro _ hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [total_eq_sum]; apply List.sum_eq_zero
      intro _ hy; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      split
      · rename_i h; obtain ⟨hne, hc⟩ := h
        dsimp [p] at hc
        cases hi : xs[i.val]? with
        | none => rw [hi] at hc; cases hc
        | some u =>
          cases hj : xs[j.val]? with
          | none => rw [hi, hj] at hc; cases hc
          | some v =>
            rw [hi, hj] at hc
            have huS : u ∈ S := Finset.mem_toList.mp (List.mem_of_getElem? hi)
            have hvS : v ∈ S := Finset.mem_toList.mp (List.mem_of_getElem? hj)
            have huv : u ≠ v := by
              intro he; subst he
              obtain ⟨hi', hui⟩ := List.getElem?_eq_some_iff.mp hi
              obtain ⟨hj', huj⟩ := List.getElem?_eq_some_iff.mp hj
              exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hxnd).mp (hui.trans huj.symm)))
            simp [validConflict, hSv u huS, hSv v hvS,
              Bool.eq_false_iff.mpr (fun ht => huv ((transcriptEq_iff u v).mp ht)),
              hSa u huS v hvS huv] at hc
      · rfl
    have hc : succinctDiagCount G p p = M := by
      unfold succinctDiagCount; rw [total_eq_sum]
      have hm : ((List.finRange N).map fun i => if (validAgree G (p i) (p i)).isSome then 1 else 0).sum =
          ((List.range N).map fun i => if i < xs.length then 1 else 0).sum := by
        congr 1; apply List.ext_getElem <;> simp
        intro i hi
        dsimp [p]
        by_cases hix : i < xs.length
        · have huS : xs[i] ∈ S := Finset.mem_toList.mp (List.getElem_mem hix)
          simp [hix, validAgree, (transcriptEq_iff _ _).mpr rfl, hSv _ huS]
        · simp [hix, validAgree]
      rw [hm, hxlen]
      have hcnt : ∀ n m, ((List.range n).map fun i => if i < m then 1 else 0).sum = min n m := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih => intro m; rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; split <;> omega
      exact hcnt N α
    dsimp only [N, M] at hid hc; omega
  · intro σ; exact (hacc_eq σ).trans_le (repairStrategies_correct G hα _ _).1

/-! ### `repairRun` equivalence and exact operation counts -/

theorem repairRun_spec (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits) :
    let tr := repairRun G p q
    let c := succinctDiagCount G p q
    tr.vertices = repairVertices G p q ∧
    tr.diagChecks = N ∧
    tr.adjQueries = c * (c - 1) / 2 ∧
    tr.adjQueries ≤ N * (N - 1) / 2 ∧
    tr.validEvals = 2 * N ∧
    tr.edgeEvals ≤ N * (N - 1) ∧
    tr.gateWork ≤ (2 * N + N * (N - 1)) * G.size := by
  let diag := (List.finRange N).filterMap fun i =>
    match validAgree G (p i) (q i) with
    | some u => some (i, u)
    | none => none
  have hgo : ∀ (seen rem : List (Fin N × Transcript G.addrBits)) (acc : List (Transcript G.addrBits))
      (adjQ edgeE work : Nat),
      let r := repairRun.go G seen rem acc adjQ edgeE work
      r.diagChecks = N ∧
      r.validEvals = 2 * N ∧
      r.adjQueries = adjQ + (seen.length + rem.length) * (seen.length + rem.length - 1) / 2 -
        seen.length * (seen.length - 1) / 2 ∧
      r.edgeEvals = edgeE + 2 * (r.adjQueries - adjQ) ∧
      r.gateWork = work + 2 * (r.adjQueries - adjQ) * circuitSize G.edge ∧
      adjQ ≤ r.adjQueries := by
    intro seen rem
    induction rem generalizing seen with
    | nil =>
      intro acc adjQ edgeE work
      simp [repairRun.go]
    | cons hd rem ih =>
      intro acc adjQ edgeE work
      rcases hd with ⟨i, u⟩
      simp only [repairRun.go]
      have h := ih ((i, u) :: seen) (if seen.all (fun x => !transcriptEq u x.2 && !G.adj u x.2) then u :: acc else acc)
        (adjQ + seen.length) (edgeE + 2 * seen.length) (work + 2 * seen.length * circuitSize G.edge)
      rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      have htri : ∀ k : Nat, (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        intro k; cases k with | zero => simp | succ k =>
          have : (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
          rw [this, Nat.add_mul_div_right _ _ (by omega)]; simp
      have hmono : ∀ a b : Nat, a ≤ b → a * (a - 1) / 2 ≤ b * (b - 1) / 2 := fun a b hab =>
        Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))
      have hle : seen.length * (seen.length - 1) / 2 ≤ (seen.length + (rem.length + 1)) * (seen.length + (rem.length + 1) - 1) / 2 :=
        hmono _ _ (by omega)
      have hle2 : (seen.length + 1) * seen.length / 2 ≤ (seen.length + (rem.length + 1)) * (seen.length + (rem.length + 1) - 1) / 2 :=
        hmono _ _ (by omega)
      let r := repairRun.go G ((i, u) :: seen) rem
        (if seen.all (fun x => !transcriptEq u x.2 && !G.adj u x.2) then u :: acc else acc)
        (adjQ + seen.length) (edgeE + 2 * seen.length) (work + 2 * seen.length * circuitSize G.edge)
      have heq3 : r.adjQueries =
          adjQ + (seen.length + (rem.length + 1)) * (seen.length + (rem.length + 1) - 1) / 2 -
            seen.length * (seen.length - 1) / 2 := by
        change r.adjQueries = _ at h3
        simp only [List.length_cons, Nat.add_sub_cancel] at h3
        rw [show seen.length + 1 + rem.length = seen.length + (rem.length + 1) by omega] at h3
        have ht := htri seen.length
        omega
      change r.edgeEvals = edgeE + 2 * seen.length + 2 * (r.adjQueries - (adjQ + seen.length)) at h4
      change r.gateWork = work + 2 * seen.length * circuitSize G.edge +
        2 * (r.adjQueries - (adjQ + seen.length)) * circuitSize G.edge at h5
      change adjQ + seen.length ≤ r.adjQueries at h6
      have he4 : r.edgeEvals = edgeE + 2 * (r.adjQueries - adjQ) := by omega
      have he5 : r.gateWork = work + 2 * (r.adjQueries - adjQ) * circuitSize G.edge := by
        rw [h5, show r.adjQueries - adjQ = seen.length + (r.adjQueries - (adjQ + seen.length)) by omega]; ring
      have he6 : adjQ ≤ r.adjQueries := by omega
      exact ⟨h1, h2, heq3, he4, he5, he6⟩
  have hdiag_len : diag.length = succinctDiagCount G p q := by
    unfold diag succinctDiagCount; rw [total_eq_sum]
    suffices ∀ xs : List (Fin N), (xs.filterMap fun i => match validAgree G (p i) (q i) with
        | some u => some (i, u) | none => none).length =
        (xs.map fun i => if (validAgree G (p i) (q i)).isSome then 1 else 0).sum from this _
    intro xs; induction xs with
    | nil => rfl
    | cons i xs ih => cases h : validAgree G (p i) (q i) <;> simp [h, ih, Nat.add_comm]
  have hdiag_le : diag.length ≤ N := by
    simpa [diag] using List.length_filterMap_le _ (List.finRange N)
  have hverts : ∀ (seen rem : List (Fin N × Transcript G.addrBits)) (acc : List (Transcript G.addrBits))
      (a b c : Nat),
      (repairRun.go G seen rem acc a b c).vertices =
        acc.reverse ++ ((List.finRange rem.length).filterMap fun k =>
          let (i, u) := rem[k.val]
          let prev := seen ++ rem.take k.val
          if prev.all (fun x => !transcriptEq u x.2 && !G.adj u x.2) then some u else none) := by
    intro seen rem
    induction rem generalizing seen with
    | nil => intro acc a b c; simp [repairRun.go]
    | cons hd rem ih =>
      intro acc a b c; rcases hd with ⟨i, u⟩
      simp only [repairRun.go, List.length_cons, List.finRange_succ, List.filterMap_cons, List.filterMap_map]
      rw [ih]
      simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        List.take_zero, List.take_succ_cons, List.append_nil, List.cons_append]
      have htail : (List.finRange rem.length).filterMap (fun k : Fin rem.length =>
          if ((i, u) :: (seen ++ rem.take k.val)).all (fun x => !transcriptEq rem[k.val].2 x.2 && !G.adj rem[k.val].2 x.2)
          then some rem[k.val].2 else none) =
        (List.finRange rem.length).filterMap (fun k : Fin rem.length =>
          if (seen ++ (i, u) :: rem.take k.val).all (fun x => !transcriptEq rem[k.val].2 x.2 && !G.adj rem[k.val].2 x.2)
          then some rem[k.val].2 else none) := by
        apply List.filterMap_congr; intro k _
        have hall : ((i, u) :: (seen ++ rem.take k.val)).all (fun y => !transcriptEq rem[k.val].2 y.2 && !G.adj rem[k.val].2 y.2) =
            (seen ++ (i, u) :: rem.take k.val).all (fun y => !transcriptEq rem[k.val].2 y.2 && !G.adj rem[k.val].2 y.2) := by
          simp [List.all_append, List.all_cons, Bool.and_left_comm]
        rw [hall]
      rw [htail]
      cases seen.all (fun y => !transcriptEq u y.2 && !G.adj u y.2) <;> simp [List.append_assoc]
  let fkeep (l : List (Fin N × Transcript G.addrBits)) : List (Transcript G.addrBits) :=
    (List.finRange l.length).filterMap fun m =>
      let x := l[m.val]
      if (l.take m.val).all (fun y => !transcriptEq x.2 y.2 && !G.adj x.2 y.2) then some x.2 else none
  have hcast : ∀ {α : Type} {a b : Nat} (h : a = b) (f : Fin b → Option α),
      (List.finRange b).filterMap f = (List.finRange a).filterMap (fun m => f ⟨m.val, h ▸ m.isLt⟩) := by
    rintro _ _ _ rfl _; rfl
  have hfkeep_snoc : ∀ (l : List (Fin N × Transcript G.addrBits)) (x : Fin N × Transcript G.addrBits),
      fkeep (l ++ [x]) = fkeep l ++
        (if l.all (fun y => !transcriptEq x.2 y.2 && !G.adj x.2 y.2) then [x.2] else []) := by
    intro l x; dsimp only [fkeep]
    rw [hcast (show l.length + 1 = (l ++ [x]).length by simp),
        List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
    congr 1
    · apply List.filterMap_congr; intro m _
      simp only [Function.comp_def, Fin.val_castSucc, List.getElem_append_left m.isLt,
        List.take_append_of_le_length m.isLt.le]
    · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last,
        List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.take_append_of_le_length le_rfl, List.take_length]
      cases l.all (fun y => !transcriptEq x.2 y.2 && !G.adj x.2 y.2) <;> rfl
  have hveq : (repairRun G p q).vertices = repairVertices G p q := by
    unfold repairRun; rw [hverts]; simp only [List.reverse_nil, List.nil_append]
    suffices ∀ (k : Nat) (hk : k ≤ N),
        fkeep (((List.finRange N).take k).filterMap fun i =>
          match validAgree G (p i) (q i) with | some u => some (i, u) | none => none) =
        ((List.finRange N).take k).filterMap (repairStrategy G p q) by
      have hN := this N le_rfl
      rw [List.take_of_length_le (show (List.finRange N).length ≤ N by simp)] at hN
      exact hN
    intro k; induction k with
    | zero => intro _; simp [fkeep]
    | succ k ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.filterMap_append, List.filterMap_append]
      simp only [List.getElem_finRange, List.filterMap_cons, List.filterMap_nil, Fin.cast_mk]
      let dk := ((List.finRange N).take k).filterMap fun i =>
        match validAgree G (p i) (q i) with | some u => some (i, u) | none => none
      let ik : Fin N := ⟨k, hk⟩
      cases hi : validAgree G (p ik) (q ik) with
      | none =>
        have hrs : repairStrategy G p q ik = none := by simp [repairStrategy, hi]
        dsimp only; rw [List.append_nil]
        exact (ih (Nat.le_of_succ_le hk)).trans (by simp [show (⟨k, hk⟩ : Fin N) = ik from rfl, hrs])
      | some u =>
        have hmem_dk : ∀ (y : Fin N × Transcript G.addrBits), y ∈ dk ↔
            y.1.val < k ∧ validAgree G (p y.1) (q y.1) = some y.2 := by
          intro ⟨j, w⟩; simp only [dk, List.mem_filterMap, List.mem_take_iff_getElem]
          constructor
          · rintro ⟨j', ⟨t, ht, hjt⟩, hvw⟩
            have hj' : j' = ⟨t, by omega⟩ := by simpa using hjt.symm
            rw [hj'] at hvw
            cases hva : validAgree G (p ⟨t, by omega⟩) (q ⟨t, by omega⟩) with
            | none => rw [hva] at hvw; cases hvw
            | some w' =>
              rw [hva, Option.some.injEq, Prod.mk.injEq] at hvw
              obtain ⟨rfl, rfl⟩ := hvw
              simp only [List.length_finRange, Nat.lt_min] at ht
              exact ⟨ht.1, hva⟩
          · rintro ⟨hjk, hvw⟩
            exact ⟨j, ⟨j.val, by simp; omega, by simp⟩, by simp [hvw]⟩
        have hkeep : repairKeepSlot G p q ik = dk.all (fun y => !transcriptEq u y.2 && !G.adj u y.2) := by
          apply Bool.eq_iff_iff.mpr
          rw [repairKeepSlot_iff, List.all_eq_true]
          constructor
          · rintro ⟨u', hu', hall⟩ ⟨j, w⟩ hjw
            rw [hi, Option.some.injEq] at hu'; subst hu'
            obtain ⟨hjk, hvw⟩ := (hmem_dk (j, w)).mp hjw
            obtain ⟨hne, ha⟩ := hall j hjk w hvw
            simp [Bool.eq_false_iff.mpr (fun ht => hne ((transcriptEq_iff u w).mp ht)), ha]
          · intro hall; refine ⟨u, hi, fun j hji w hvw => ?_⟩
            have h1 := hall (j, w) ((hmem_dk (j, w)).mpr ⟨hji, hvw⟩)
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
            exact ⟨fun ht => Bool.false_ne_true (h1.1.symm.trans ((transcriptEq_iff u w).mpr ht)), h1.2⟩
        dsimp only
        have h1 := hfkeep_snoc dk (ik, u)
        have h2 := ih (Nat.le_of_succ_le hk)
        have hrs : repairStrategy G p q ⟨k, hk⟩ =
            if dk.all (fun y => !transcriptEq u y.2 && !G.adj u y.2) = true then some u else none := by
          unfold repairStrategy; rw [show (⟨k, hk⟩ : Fin N) = ik from rfl, hkeep, hi]
        refine h1.trans ?_
        rw [h2, hrs]; dsimp only
        cases dk.all (fun y => !transcriptEq u y.2 && !G.adj u y.2) <;> rfl
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := hgo [] diag [] 0 0 (2 * N * circuitSize G.valid)
  simp only [List.length_nil, Nat.zero_add, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, hdiag_len] at h3 h4 h5
  have hle : succinctDiagCount G p q * (succinctDiagCount G p q - 1) / 2 ≤ N * (N - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (hdiag_len ▸ hdiag_le) (Nat.sub_le_sub_right (hdiag_len ▸ hdiag_le) 1))
  have hedge : (repairRun G p q).edgeEvals ≤ N * (N - 1) := by
    change (repairRun.go G [] diag [] 0 0 (2 * N * circuitSize G.valid)).edgeEvals ≤ _
    rw [h4, h3]; omega
  refine ⟨hveq, h1, h3, h3.le.trans hle, h2, hedge, ?_⟩
  change (repairRun.go G [] diag [] 0 0 (2 * N * circuitSize G.valid)).gateWork ≤ _
  rw [h5]; unfold SuccinctGraph.size
  have h2a : 2 * (repairRun.go G [] diag [] 0 0 (2 * N * circuitSize G.valid)).adjQueries ≤ N * (N - 1) := by
    rw [h3]; omega
  nlinarith [circuitSize G.valid, circuitSize G.edge]

theorem compileConflictGame_size (G : SuccinctGraph) (s : Nat) :
    (compileConflictGame G s).r = 2 * s ∧
    (compileConflictGame G s).q₁ = s ∧
    (compileConflictGame G s).q₂ = s ∧
    (compileConflictGame G s).a₁ = 1 + G.addrBits ∧
    (compileConflictGame G s).a₂ = 1 + G.addrBits ∧
    (compileConflictGame G s).totalGates = 2 * G.valid.gateCount + 2 * G.edge.gateCount + 1 ∧
    (compileConflictGame G s).totalFormulaNodes ≤
      2 * G.valid.formulaNodes + 2 * G.edge.formulaNodes + 18 * s + 18 * G.addrBits + 80 := by
  have hproj_g : ∀ (n : Nat) (i : Fin n), (BooleanCircuit.projection i).gateCount = 0 := fun _ _ => rfl
  have hproj_f : ∀ (n : Nat) (i : Fin n), (BooleanCircuit.projection i).formulaNodes = 0 := fun _ _ => rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold SuccinctTwoProverGame.totalGates compileConflictGame; dsimp only
    simp only [hproj_g, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, Nat.zero_add]
    change 0 + G.valid.gateCount + G.valid.gateCount + G.edge.gateCount + G.edge.gateCount + 1 = _; omega
  · unfold SuccinctTwoProverGame.totalFormulaNodes compileConflictGame; dsimp only
    simp only [hproj_f, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, Nat.zero_add]
    change (CircuitBody.push _ _).formulaNodes ≤ _
    rw [CircuitBody.push_formulaNodes, CircuitBody.embed_formulaNodes, CircuitBody.embed_formulaNodes,
        CircuitBody.embed_formulaNodes, CircuitBody.embed_formulaNodes]
    have h0 : (CircuitBody.empty (2 * s + (1 + G.addrBits) + (1 + G.addrBits))).formulaNodes = 0 := rfl
    have hcaf : ∀ (tot vu vv euv evu : Nat) hdim hvu hvv heuv hevu,
        (conflictAcceptFormula s G.addrBits tot vu vv euv evu hdim hvu hvv heuv hevu).size ≤
          18 * s + 18 * G.addrBits + 80 := by
      intro tot vu vv euv evu hdim hvu hvv heuv hevu
      unfold conflictAcceptFormula; dsimp only
      have hs := formulaWordEq_size (α := Fin tot) (n := s)
        (fun k => .input ⟨k.val, by omega⟩) (fun k => .input ⟨s + k.val, by omega⟩) 1
        (fun _ => le_rfl) (fun _ => le_rfl)
      have hb := formulaWordEq_size (α := Fin tot) (n := G.addrBits)
        (fun k => .input ⟨2 * s + 1 + k.val, by omega⟩) (fun k => .input ⟨2 * s + 2 + G.addrBits + k.val, by omega⟩) 1
        (fun _ => le_rfl) (fun _ => le_rfl)
      simp only [UnboundedFormula.size_select, UnboundedFormula.size_both, UnboundedFormula.size_either,
        UnboundedFormula.size_neg, UnboundedFormula.size_input, UnboundedFormula.size_literal]
      omega
    rw [h0]
    exact Nat.le_trans (Nat.add_le_add_left (hcaf _ _ _ _ _ _ _ _ _ _) _) (by omega)

end NPOracle.ReverseGame
