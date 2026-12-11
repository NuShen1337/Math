import Theoretical.Reverse.ReverseGameR1Emit
import Theoretical.Reverse.ReverseGameR2

namespace NPOracle.BitEmit

open ThresholdEncoding ActualRankEncoding SATQueryCertificate ReverseGame

variable {A : Type} {s : A → List Bool}

/-! ### R2 conflict-game polynomial-time compiler -/

theorem Writes.compileConflictGame {G : A → SuccinctGraph} {sl : A → Nat}
    (hb : Counts s (fun a => (G a).addrBits))
    (hv : Writes s (fun a => encodeCircuit (G a).valid))
    (he : Writes s (fun a => encodeCircuit (G a).edge))
    (hs : Counts s sl) :
    Writes s (fun a => encodeGame (ReverseGame.compileConflictGame (G a) (sl a))) := by
  let b := fun a => (G a).addrBits
  let n := fun a => 2 * sl a + (1 + b a) + (1 + b a)
  have h2s := (Counts.constant s 2).mul hs
  have h1b := (Counts.constant s 1).add hb
  have hn : Counts s n := (h2s.add h1b).add h1b
  let B0 := fun a => CircuitBody.empty (n a)
  let argU : ∀ a, Fin (b a) → Fin (n a + (B0 a).gateCount) := fun a k => ⟨2 * sl a + 1 + k.val, by simp [B0, n]; omega⟩
  let B1 := fun a => (B0 a).embed (G a).valid (argU a)
  let argV : ∀ a, Fin (b a) → Fin (n a + (B1 a).gateCount) := fun a k => ⟨2 * sl a + 2 + b a + k.val, by simp [B1, B0, n]; omega⟩
  let B2 := fun a => (B1 a).embed (G a).valid (argV a)
  let argUV : ∀ a, Fin (2 * b a) → Fin (n a + (B2 a).gateCount) := fun a k =>
    ⟨if k.val < b a then 2 * sl a + 1 + k.val else 2 * sl a + 2 + b a + (k.val - b a),
      by simp [B2, B1, B0, n]; split <;> omega⟩
  let B3 := fun a => (B2 a).embed (G a).edge (argUV a)
  let argVU : ∀ a, Fin (2 * b a) → Fin (n a + (B3 a).gateCount) := fun a k =>
    ⟨if k.val < b a then 2 * sl a + 2 + b a + k.val else 2 * sl a + 1 + (k.val - b a),
      by simp [B3, B2, B1, B0, n]; split <;> omega⟩
  let B4 := fun a => (B3 a).embed (G a).edge (argVU a)
  have hw := Counts.index s
  have hsrc := Writes.liftIndex (Writes.input s)
  have hbI := hb.pull Prod.fst hsrc
  have h2sI := h2s.pull Prod.fst hsrc
  have offU := h2sI.add (Counts.constant _ 1)
  have offV := (h2sI.add (Counts.constant _ 2)).add hbI
  obtain ⟨hgv, hvu, hr1⟩ := Writes.embed_parts (shift := fun a => n a + (B0 a).gateCount) (arg := argU)
    (fun a w => 2 * sl a + 1 + w) (hn.same fun _ => rfl) hb hv (offU.add hw) (fun _ _ => rfl)
  have hsh1 : Counts s (fun a => n a + (B1 a).gateCount) := (hn.add hgv).same fun _ => by dsimp [B1, B0, CircuitBody.embed, CircuitBody.empty]; omega
  obtain ⟨_, hvv, hr2⟩ := Writes.embed_parts (shift := fun a => n a + (B1 a).gateCount) (arg := argV)
    (fun a w => 2 * sl a + 2 + b a + w) hsh1 hb hv (offV.add hw) (fun _ _ => rfl)
  have hsh2 : Counts s (fun a => n a + (B2 a).gateCount) := (hsh1.add hgv).same fun _ => by dsimp [B2, B1, B0, CircuitBody.embed]; omega
  obtain ⟨hge, heuv, hr3⟩ := Writes.embed_parts (shift := fun a => n a + (B2 a).gateCount) (arg := argUV)
    (fun a w => if w < b a then 2 * sl a + 1 + w else 2 * sl a + 2 + b a + (w - b a))
    hsh2 ((Counts.constant s 2).mul hb) he
    ((Counts.ite (hw.lt hbI) (offU.add hw) (offV.add (hw.sub hbI))).same fun v => by
      by_cases h : v.2 < (G v.1).addrBits <;> simp [b, h])
    (fun _ _ => rfl)
  have hsh3 : Counts s (fun a => n a + (B3 a).gateCount) := (hsh2.add hge).same fun _ => by dsimp [B3, B2, B1, B0, CircuitBody.embed]; omega
  obtain ⟨_, hevu, hr4⟩ := Writes.embed_parts (shift := fun a => n a + (B3 a).gateCount) (arg := argVU)
    (fun a w => if w < b a then 2 * sl a + 2 + b a + w else 2 * sl a + 1 + (w - b a))
    hsh3 ((Counts.constant s 2).mul hb) he
    ((Counts.ite (hw.lt hbI) (offV.add hw) (offU.add (hw.sub hbI))).same fun v => by
      by_cases h : v.2 < (G v.1).addrBits <;> simp [b, h])
    (fun _ _ => rfl)
  let tot := fun a => n a + (B4 a).gateCount
  have htot : Counts s tot := (hsh3.add hge).same fun _ => by dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed]; omega
  have hgc : Counts s (fun a => (B4 a).gateCount + 1) :=
    (((hgv.add hgv).add (hge.add hge)).add (Counts.constant s 1)).same fun _ => by dsimp [B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; omega
  let p : ∀ a, UnboundedFormula (Fin (tot a)) := fun a =>
    conflictAcceptFormula (sl a) (b a) (tot a)
      ((B0 a).embedOut (G a).valid (argU a)).val
      ((B1 a).embedOut (G a).valid (argV a)).val
      ((B2 a).embedOut (G a).edge (argUV a)).val
      ((B3 a).embedOut (G a).edge (argVU a)).val
      (by dsimp only [tot, n]; omega)
      (by have := ((B0 a).embedOut (G a).valid (argU a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
      (by have := ((B1 a).embedOut (G a).valid (argV a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
      (by have := ((B2 a).embedOut (G a).edge (argUV a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
      ((B3 a).embedOut (G a).edge (argVU a)).isLt
  have hp : Writes s (fun a => encodeFormula (p a)) := by
    have hsi := Writes.formulaWordEq hs (n := tot)
      (fun a k => .input ⟨k.val, by dsimp [tot, n]; omega⟩)
      (fun a k => .input ⟨sl a + k.val, by dsimp [tot, n]; omega⟩)
      (Writes.formulaInput (n := fun z : Rows sl => tot z.1) (fun z : Rows sl => ⟨z.2.val, by dsimp [tot, n]; omega⟩) (Counts.column s sl))
      (Writes.formulaInput (n := fun z : Rows sl => tot z.1) (fun z : Rows sl => ⟨sl z.1 + z.2.val, by dsimp [tot, n]; omega⟩) ((hs.row sl).add (Counts.column s sl)))
    have ha1 := Writes.formulaInput (n := tot) (fun a => ⟨2 * sl a, by dsimp [tot, n]; omega⟩) h2s
    have ha2 := Writes.formulaInput (n := tot) (fun a => ⟨2 * sl a + 1 + b a, by dsimp [tot, n]; omega⟩)
      ((h2s.add (Counts.constant s 1)).add hb)
    have hbr := hb.row b; have h2sr := h2s.row b; have hkb := Counts.column s b
    have huv := Writes.formulaWordEq hb (n := tot)
      (fun a k => .input ⟨2 * sl a + 1 + k.val, by have := k.isLt; dsimp only [tot, n, b] at *; omega⟩)
      (fun a k => .input ⟨2 * sl a + 2 + b a + k.val, by have := k.isLt; dsimp only [tot, n, b] at *; omega⟩)
      (Writes.formulaInput (n := fun z : Rows b => tot z.1) (fun z : Rows b => ⟨2 * sl z.1 + 1 + z.2.val, by have := z.2.isLt; dsimp only [tot, n, b] at *; omega⟩)
        ((h2sr.add (Counts.constant _ 1)).add hkb))
      (Writes.formulaInput (n := fun z : Rows b => tot z.1) (fun z : Rows b => ⟨2 * sl z.1 + 2 + b z.1 + z.2.val, by have := z.2.isLt; dsimp only [tot, n, b] at *; omega⟩)
        (((h2sr.add (Counts.constant _ 2)).add hbr).add hkb))
    have hbothAct := Writes.formulaBoth ha1 ha2
    have hbothVal := Writes.formulaBoth
      (Writes.formulaInput (n := tot) (fun a => ⟨((B0 a).embedOut (G a).valid (argU a)).val, by
        have := ((B0 a).embedOut (G a).valid (argU a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega⟩) hvu)
      (Writes.formulaInput (n := tot) (fun a => ⟨((B1 a).embedOut (G a).valid (argV a)).val, by
        have := ((B1 a).embedOut (G a).valid (argV a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega⟩) hvv)
    have hadj := Writes.formulaEither
      (Writes.formulaInput (n := tot) (fun a => ⟨((B2 a).embedOut (G a).edge (argUV a)).val, by
        have := ((B2 a).embedOut (G a).edge (argUV a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega⟩) heuv)
      (Writes.formulaInput (n := tot) (fun a => ((B3 a).embedOut (G a).edge (argVU a))) hevu)
    exact Writes.formulaSelect hsi
      (Writes.formulaBoth hbothAct (Writes.formulaBoth hbothVal huv))
      (Writes.formulaSelect hbothAct
        (Writes.formulaBoth hbothVal (Writes.formulaBoth (Writes.formulaNeg huv) (Writes.formulaNeg hadj)))
        (Writes.formulaLiteral' (n := tot) (fun _ => true) (Tests.fixed s true)))
  have hacc : Writes s (fun a => encodeCircuit (ReverseGame.compileConflictGame (G a) (sl a)).accept) := by
    refine ((hgc.unary.append htot.unary).append ((((hr1.append hr2).append hr3).append hr4).append hp)).eq fun a => ?_
    unfold ReverseGame.compileConflictGame
    change _ = unary ((B4 a).gateCount + 1) ++ unary (tot a) ++
      encodeFields (fun i => encodeFormula (((B4 a).push (p a)).gate i))
    rw [CircuitBody.encodeFields_push, CircuitBody.encodeFields_embed,
        CircuitBody.encodeFields_embed, CircuitBody.encodeFields_embed, CircuitBody.encodeFields_embed]
    have he0 : encodeFields (fun i => encodeFormula ((B0 a).gate i)) = [] := rfl
    simp only [he0, List.nil_append, List.append_assoc]; rfl
  have hq1 : Writes s (fun a => frameTable (List.ofFn fun i : Fin (sl a) =>
      encodeCircuit (BooleanCircuit.projection (⟨i.val, by omega⟩ : Fin (2 * sl a))))) := by
    refine (Writes.tableFn hs
      (fun a i => encodeCircuit (BooleanCircuit.projection (⟨i.val, by omega⟩ : Fin (2 * sl a))))
      (((Writes.fixed _ [false]).append (Counts.column s sl).unary).eq fun z => by
        simp [encodeCircuit, BooleanCircuit.projection, encodeFields, unary])).eq fun _ => rfl
  have hq2 : Writes s (fun a => frameTable (List.ofFn fun j : Fin (sl a) =>
      encodeCircuit (BooleanCircuit.projection (⟨sl a + j.val, by omega⟩ : Fin (2 * sl a))))) := by
    refine (Writes.tableFn hs
      (fun a j => encodeCircuit (BooleanCircuit.projection (⟨sl a + j.val, by omega⟩ : Fin (2 * sl a))))
      (((Writes.fixed _ [false]).append ((hs.row sl).add (Counts.column s sl)).unary).eq fun z => by
        simp [encodeCircuit, BooleanCircuit.projection, encodeFields, unary])).eq fun _ => rfl
  have hall := (((((h2s.unary.append hs.unary).append hs.unary).append h1b.unary).append h1b.unary).append hq1).append (hq2.append hacc)
  exact hall.eq fun a => by simp [encodeGame, ReverseGame.compileConflictGame, List.append_assoc]

private def dummyGraph₂ : SuccinctGraph :=
  ⟨0, BooleanCircuit.constant 0 false, BooleanCircuit.constant 0 false⟩

theorem Computes.compileConflictGameBits : Computes compileConflictGameBits := by
  apply Writes.computes
  have hu := (Writes.input id).readUnary_ok
  have hs := (Writes.input id).readUnary_val
  have hrest := (Writes.input id).readUnary_rest
  obtain ⟨hokG, hb, hv, he⟩ := hrest.readGraph_parts
  let G : List Bool → SuccinctGraph := fun w => (readGraph (((readUnary w).map Prod.snd).getD [])).getD dummyGraph₂
  let sl : List Bool → Nat := fun w => ((readUnary w).map Prod.fst).getD 0
  have hbG : Counts id (fun w => (G w).addrBits) := hb.same fun w => by
    dsimp [G]; cases readGraph _ <;> rfl
  have hvG : Writes id (fun w => encodeCircuit (G w).valid) :=
    (Writes.branch hokG hv (Writes.fixed id (encodeCircuit dummyGraph₂.valid))).eq fun w =>
      opt_getD_branch (readGraph (((readUnary w).map Prod.snd).getD [])) dummyGraph₂ (fun g => encodeCircuit g.valid)
  have heG : Writes id (fun w => encodeCircuit (G w).edge) :=
    (Writes.branch hokG he (Writes.fixed id (encodeCircuit dummyGraph₂.edge))).eq fun w =>
      opt_getD_branch (readGraph (((readUnary w).map Prod.snd).getD [])) dummyGraph₂ (fun g => encodeCircuit g.edge)
  have hcomp := Writes.compileConflictGame hbG hvG heG hs
  refine (Writes.branch (hu.and hokG) hcomp (Writes.fixed id [])).eq fun w => ?_
  unfold ReverseGame.compileConflictGameBits
  have haux : ∀ (o : Option (Nat × List Bool)) (g : Option (Nat × List Bool) → List Bool),
      (∀ k rest, g (some (k, rest)) =
        (if (readGraph rest).isSome = true then
          encodeGame (ReverseGame.compileConflictGame ((readGraph rest).getD dummyGraph₂) k) else [])) →
      g none = [] →
      (if (o.isSome && (readGraph ((o.map Prod.snd).getD [])).isSome) = true then
        encodeGame (ReverseGame.compileConflictGame ((readGraph ((o.map Prod.snd).getD [])).getD dummyGraph₂) ((o.map Prod.fst).getD 0))
       else []) = g o := by
    rintro (_ | ⟨k, rest⟩) g h1 h0
    · exact h0.symm
    · simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]; exact (h1 k rest).symm
  dsimp only [id_eq, G]
  exact haux (readUnary w)
    (fun o => match o with
      | some (s, rest) => match readGraph rest with
        | some G => encodeGame (ReverseGame.compileConflictGame G s)
        | none => []
      | none => [])
    (fun k rest => (opt_match_branch (readGraph rest) dummyGraph₂
      (fun G => encodeGame (ReverseGame.compileConflictGame G k))
      (fun og => match og with | some G => encodeGame (ReverseGame.compileConflictGame G k) | none => [])
      rfl (fun _ => rfl)).symm)
    rfl

/-! ### R2 polynomial-time deterministic strategy-repair TM -/

private theorem encodeOptionVertex_len {b : Nat} (o : Option (Transcript b)) :
    (encodeOptionVertex o).length = 1 + b := by
  cases o <;> simp [encodeOptionVertex, Nat.add_comm]

private theorem encodeStrategy_len {N b : Nat} (p : SuccinctStrategy N b) :
    (encodeStrategy p).length = N * (1 + b) := by
  unfold encodeStrategy
  have : ∀ xs : List (Fin N), (xs.flatMap fun i => encodeOptionVertex (p i)).length = xs.length * (1 + b) := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih => simp [encodeOptionVertex_len, ih, Nat.succ_mul, Nat.add_comm]
  simpa using this (List.finRange N)

private theorem encodeStrategy_slice {N b : Nat} (p : SuccinctStrategy N b) (i : Fin N) :
    ((encodeStrategy p).drop (i.val * (1 + b))).take (1 + b) = encodeOptionVertex (p i) := by
  unfold encodeStrategy
  have hsplit : List.finRange N = (List.finRange N).take i.val ++ ([i] ++ (List.finRange N).drop (i.val + 1)) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange N)]
    congr 1
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_append]
  have hl : ((List.finRange N).take i.val |>.flatMap fun j => encodeOptionVertex (p j)).length = i.val * (1 + b) := by
    have : ∀ xs : List (Fin N), (xs.flatMap fun j => encodeOptionVertex (p j)).length = xs.length * (1 + b) := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih => simp [encodeOptionVertex_len, ih, Nat.succ_mul, Nat.add_comm]
    rw [this]; simp [Nat.le_of_lt i.isLt]
  rw [List.drop_append_of_le_length hl.ge, ← hl, List.drop_length, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.take_append_of_le_length (encodeOptionVertex_len _).ge]
  exact List.take_of_length_le (encodeOptionVertex_len _).le

private def optionWord {b : Nat} : Option (Transcript b) → Transcript b
  | none => fun _ => false
  | some u => u

private theorem encodeOptionVertex_parts {b : Nat} (o : Option (Transcript b)) :
    (encodeOptionVertex o)[0]?.getD false = o.isSome ∧
    (encodeOptionVertex o).tail = List.ofFn (optionWord o) := by
  cases o with
  | none => simp [encodeOptionVertex, optionWord]
  | some u => simp [encodeOptionVertex, optionWord]

theorem repairStrategies_polytime_TM :
    ∃ M : Generator,
      ∀ (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits),
        M.generate (encodeRepairInput G p q) = encodeVertexList (repairVertices G p q) := by
  let Inp := Σ (G : SuccinctGraph) (N : Nat), SuccinctStrategy N G.addrBits × SuccinctStrategy N G.addrBits
  let enc : Inp → List Bool := fun x => encodeRepairInput x.1 x.2.2.1 x.2.2.2
  suffices h : Writes enc (fun x => encodeVertexList (repairVertices x.1 x.2.2.1 x.2.2.2)) by
    obtain ⟨M, hM⟩ := h
    exact ⟨M, fun G N p q => hM ⟨G, N, p, q⟩⟩
  have hrf1 := (Writes.input enc).readFrame_parts
  have hgEnc : Writes enc (fun x => encodeGraph x.1) :=
    hrf1.2.1.eq fun x => by simp [enc, encodeRepairInput, readFrame_encode]
  have hrest : Writes enc (fun x => unary x.2.1 ++ encodeStrategy x.2.2.1 ++ encodeStrategy x.2.2.2) :=
    hrf1.2.2.eq fun x => by simp [enc, encodeRepairInput, readFrame_encode]
  obtain ⟨hb, hgFrame⟩ := Writes.splitUnary (n := fun x : Inp => x.1.addrBits)
    (w := fun x : Inp => frame (encodeCircuit x.1.valid) (encodeCircuit x.1.edge)) hgEnc
  have hrf2 := hgFrame.readFrame_parts
  have hv : Writes enc (fun x => encodeCircuit x.1.valid) := hrf2.2.1.eq fun x => by simp [readFrame_encode]
  have he : Writes enc (fun x => encodeCircuit x.1.edge) := hrf2.2.2.eq fun x => by simp [readFrame_encode]
  obtain ⟨hN, hpq⟩ := Writes.splitUnary (n := fun x => x.2.1)
    (w := fun x => encodeStrategy x.2.2.1 ++ encodeStrategy x.2.2.2)
    (hrest.eq fun x => by simp [List.append_assoc])
  have h1b := (Counts.constant enc 1).add hb
  have hlen := hN.mul h1b
  have hpBits : Writes enc (fun x => encodeStrategy x.2.2.1) := (hpq.take hlen).eq fun x => by
    rw [List.take_append_of_le_length (encodeStrategy_len _).ge, List.take_of_length_le (encodeStrategy_len _).le]
  have hqBits : Writes enc (fun x => encodeStrategy x.2.2.2) := (hpq.drop hlen).eq fun x => by
    rw [List.drop_append_of_le_length (encodeStrategy_len _).ge, ← encodeStrategy_len x.2.2.1, List.drop_length, List.nil_append]
  let encN := rowInput enc (fun x => x.2.1)
  have hiN := Counts.column enc (fun x => x.2.1)
  have hbN := hb.row (fun x => x.2.1)
  have h1bN := h1b.row (fun x => x.2.1)
  have hvN := hv.row (fun x => x.2.1)
  have hpSlot : Writes encN (fun z => encodeOptionVertex (z.1.2.2.1 z.2)) :=
    (((hpBits.row _).drop (hiN.mul h1bN)).take h1bN).eq fun z => encodeStrategy_slice z.1.2.2.1 z.2
  have hqSlot : Writes encN (fun z => encodeOptionVertex (z.1.2.2.2 z.2)) :=
    (((hqBits.row _).drop (hiN.mul h1bN)).take h1bN).eq fun z => encodeStrategy_slice z.1.2.2.2 z.2
  have hpAct : Tests encN (fun z => (z.1.2.2.1 z.2).isSome) :=
    (hpSlot.bit (Counts.constant encN 0)).same fun z => (encodeOptionVertex_parts _).1
  have hqAct : Tests encN (fun z => (z.1.2.2.2 z.2).isSome) :=
    (hqSlot.bit (Counts.constant encN 0)).same fun z => (encodeOptionVertex_parts _).1
  have hpW : Writes encN (fun z => List.ofFn (optionWord (z.1.2.2.1 z.2))) :=
    hpSlot.tail.eq fun z => (encodeOptionVertex_parts _).2
  have hqW : Writes encN (fun z => List.ofFn (optionWord (z.1.2.2.2 z.2))) :=
    hqSlot.tail.eq fun z => (encodeOptionVertex_parts _).2
  have heqW : Tests encN (fun z => transcriptEq (optionWord (z.1.2.2.1 z.2)) (optionWord (z.1.2.2.2 z.2))) := by
    have hte := Tests.every hbN (fun z k => optionWord (z.1.2.2.1 z.2) k == optionWord (z.1.2.2.2 z.2) k)
      (((hpW.row _).bit (Counts.column _ _)).beq' ((hqW.row _).bit (Counts.column _ _)) |>.same fun w => by
        simp [w.2.isLt])
    exact hte.same fun z => by apply Bool.eq_iff_iff.mpr; simp [transcriptEq, List.all_eq_true]
  have hvalW : Tests encN (fun z => z.1.1.isValid (optionWord (z.1.2.2.1 z.2))) :=
    Tests.evalCircuit hbN hvN hpW
  have hagree : Tests encN (fun z => (validAgree z.1.1 (z.1.2.2.1 z.2) (z.1.2.2.2 z.2)).isSome) := by
    refine (((hpAct.and hqAct).and heqW).and hvalW).same fun z => ?_
    cases z.1.2.2.1 z.2 <;> cases z.1.2.2.2 z.2 <;> simp [validAgree, optionWord]
    rename_i u v; cases transcriptEq u v <;> cases z.1.1.isValid u <;> rfl
  let encNJ := rowInput encN (fun z => z.2.val)
  have hkeep : Tests encN (fun z => repairKeepSlot z.1.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
    have hjKey : Writes encNJ (fun w => encN ⟨w.1.1, ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩⟩) :=
      (Counts.column encN (fun z => z.2.val)).unary.append ((Writes.input enc).row _ |>.row _)
    have hagJ : Tests encNJ (fun w => (validAgree w.1.1.1 (w.1.1.2.2.1 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩)
        (w.1.1.2.2.2 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩)).isSome) :=
      hagree.pull (fun w : Rows (fun z : Rows (fun x : Inp => x.2.1) => z.2.val) =>
        (⟨w.1.1, ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩⟩ : Rows (fun x : Inp => x.2.1))) hjKey
    have huNJ := hpW.row (fun z => z.2.val)
    have hwNJ := hpW.pull (fun w : Rows (fun z : Rows (fun x : Inp => x.2.1) => z.2.val) =>
      (⟨w.1.1, ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩⟩ : Rows (fun x : Inp => x.2.1))) hjKey
    have hbNJ := hbN.row (fun z => z.2.val)
    have heNJ := (he.row (fun x => x.2.1)).row (fun z => z.2.val)
    have heqUW : Tests encNJ (fun w => transcriptEq
        (optionWord (w.1.1.2.2.1 w.1.2))
        (optionWord (w.1.1.2.2.1 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩))) := by
      refine (Tests.every hbNJ
        (fun w k => optionWord (w.1.1.2.2.1 w.1.2) k ==
          optionWord (w.1.1.2.2.1 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩) k)
        (((huNJ.row _).bit (Counts.column _ _)).beq'
        ((hwNJ.row _).bit (Counts.column _ _)) |>.same fun t => by simp [t.2.isLt])).same fun w => by
          apply Bool.eq_iff_iff.mpr; simp [transcriptEq, List.all_eq_true]
    have hjoin : ∀ {b : Nat} (u v : Transcript b), List.ofFn u ++ List.ofFn v = List.ofFn (joinPair u v) := by
      intro b u v; apply List.ext_getElem <;> simp [Nat.two_mul]
      intro i hi; by_cases h : i < b
      · rw [List.getElem_append_left (by simp [h])]; simp [joinPair, h]
      · rw [List.getElem_append_right (by simp; omega)]; simp [joinPair, h]
    have he1 := Tests.evalCircuit ((Counts.constant encNJ 2).mul hbNJ) heNJ
      ((huNJ.append hwNJ).eq fun w => hjoin (optionWord (w.1.1.2.2.1 w.1.2))
        (optionWord (w.1.1.2.2.1 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩)))
    have he2 := Tests.evalCircuit ((Counts.constant encNJ 2).mul hbNJ) heNJ
      ((hwNJ.append huNJ).eq fun w => hjoin (optionWord (w.1.1.2.2.1 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩))
        (optionWord (w.1.1.2.2.1 w.1.2)))
    have hall := Tests.every hiN
      (fun z j => match validAgree z.1.1 (z.1.2.2.1 ⟨j.val, j.isLt.trans z.2.isLt⟩)
            (z.1.2.2.2 ⟨j.val, j.isLt.trans z.2.isLt⟩) with
        | none => true
        | some w => !transcriptEq (optionWord (z.1.2.2.1 z.2)) w &&
            !z.1.1.adj (optionWord (z.1.2.2.1 z.2)) w)
      ((hagJ.not.or (heqUW.not.and (he1.or he2).not)).same fun w => by
        cases hvj : validAgree w.1.1.1 (w.1.1.2.2.1 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩)
            (w.1.1.2.2.2 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩) with
        | none => rfl
        | some v =>
          have hpv := ((validAgree_some_iff _ _ _ v).mp hvj).1
          simp [hpv, optionWord, SuccinctGraph.adj])
    refine (hagree.and hall).same fun z => ?_
    unfold repairKeepSlot
    cases hvi : validAgree z.1.1 (z.1.2.2.1 z.2) (z.1.2.2.2 z.2) with
    | none => rfl
    | some u =>
      have hpu := ((validAgree_some_iff _ _ _ u).mp hvi).1
      apply Bool.eq_iff_iff.mpr
      simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const, hpu, optionWord]
      refine forall_congr' fun j => ?_
      cases validAgree z.1.1 (z.1.2.2.1 ⟨j.val, j.isLt.trans z.2.isLt⟩) (z.1.2.2.2 ⟨j.val, j.isLt.trans z.2.isLt⟩) <;> rfl
  have hcnt : Counts enc (fun x => (repairVertices x.1 x.2.2.1 x.2.2.2).length) := by
    refine (Counts.filter hN (fun x i => repairKeepSlot x.1 x.2.2.1 x.2.2.2 i) hkeep).same fun x => ?_
    unfold repairVertices; rw [Fin.sum_univ_def]
    suffices ∀ xs : List (Fin x.2.1),
        (xs.map fun i => if repairKeepSlot x.1 x.2.2.1 x.2.2.2 i = true then 1 else 0).sum =
        (xs.filterMap (repairStrategy x.1 x.2.2.1 x.2.2.2)).length from this _
    intro xs; induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
      cases hk : repairKeepSlot x.1 x.2.2.1 x.2.2.2 i with
      | false => simp only [hk, Bool.false_eq_true, ↓reduceIte, repairStrategy, Nat.zero_add]; exact ih
      | true =>
        obtain ⟨u, hu, _⟩ := (repairKeepSlot_iff _ _ _ i).mp hk
        simp only [hk, ↓reduceIte, repairStrategy, hu, List.length_cons, ih, Nat.add_comm 1]
  have hflat : Writes enc (fun x => (repairVertices x.1 x.2.2.1 x.2.2.2).flatMap List.ofFn) := by
    have hr := Writes.rows hN
      (fun x i => match repairStrategy x.1 x.2.2.1 x.2.2.2 i with | none => [] | some u => List.ofFn u)
      ((Writes.branch hkeep hpW (Writes.fixed encN [])).eq fun z => by
        unfold repairStrategy
        cases hk : repairKeepSlot z.1.1 z.1.2.2.1 z.1.2.2.2 z.2 with
        | false => rfl
        | true =>
          obtain ⟨u, hu, _⟩ := (repairKeepSlot_iff _ _ _ z.2).mp hk
          have hpu := ((validAgree_some_iff _ _ _ u).mp hu).1
          dsimp only; rw [ite_eq_left rfl, hu, hpu]; rfl)
    refine hr.eq fun x => ?_
    unfold repairVertices
    suffices ∀ xs : List (Fin x.2.1),
        (xs.flatMap fun i => match repairStrategy x.1 x.2.2.1 x.2.2.2 i with | none => [] | some u => List.ofFn u) =
        (xs.filterMap (repairStrategy x.1 x.2.2.1 x.2.2.2)).flatMap List.ofFn from this _
    intro xs; induction xs with
    | nil => rfl
    | cons i xs ih => cases h : repairStrategy x.1 x.2.2.1 x.2.2.2 i <;> simp [h, ih]
  exact hcnt.unary.append hflat

end NPOracle.BitEmit
