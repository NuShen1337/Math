import Theoretical.Reverse.ReverseGameCircuitEmit
import Theoretical.Reverse.ReverseGameR1

namespace NPOracle.BitEmit

open ThresholdEncoding ActualRankEncoding SATQueryCertificate ReverseGame

variable {A : Type} {s : A → List Bool}

/-! ### Reusable `CircuitBody.embed` and `embedFamily` stream writers -/

/-- Compute the gate-stream suffix produced by `CircuitBody.embed` and its output wire index. -/
theorem Writes.embed_parts {shift m : A → Nat}
    {sub : ∀ a, BooleanCircuit (m a)}
    {arg : ∀ a, Fin (m a) → Fin (shift a)}
    (argExt : A → Nat → Nat)
    (hshift : Counts s shift) (hm : Counts s m)
    (hsub : Writes s (fun a => encodeCircuit (sub a)))
    (harg : Counts (indexedWord s) (fun v => argExt v.1 v.2))
    (harg_eq : ∀ a (j : Fin (m a)), argExt a j.val = (arg a j).val) :
    Counts s (fun a => (sub a).gateCount) ∧
    Counts s (fun a => (CircuitBody.embedWire (arg a) (sub a).output).val) ∧
    Writes s (fun a =>
      ReverseGame.remapStream (fun w => if h : w < m a then (arg a ⟨w, h⟩).val else shift a + (w - m a))
        (encodeFields (fun j => encodeFormula ((sub a).gate j)))) := by
  obtain ⟨hg, ho, hfields⟩ := hsub.encodeCircuit_parts
  have hargO := harg.pull (fun a => (a, (sub a).output.val)) (ho.unary.append (Writes.input s))
  have hout : Counts s (fun a => (CircuitBody.embedWire (arg a) (sub a).output).val) := by
    refine (Counts.ite (ho.lt hm) hargO (hshift.add (ho.sub hm))).same fun a => ?_
    unfold CircuitBody.embedWire
    by_cases h : (sub a).output.val < m a
    · simp only [h, decide_true, ite_true, dite_true, Fin.val_castAdd, harg_eq a ⟨_, h⟩]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, dite_false]
  let f : A → Nat → Nat := fun a w =>
    if h : w < m a then (arg a ⟨w, h⟩).val else shift a + (w - m a)
  have hf : Counts (indexedWord s) (fun v => f v.1 v.2) := by
    have hw := Counts.index s
    have hsrc := Writes.liftIndex (Writes.input s)
    have hm' := hm.pull Prod.fst hsrc
    have hsh' := hshift.pull Prod.fst hsrc
    refine (Counts.ite (hw.lt hm') harg (hsh'.add (hw.sub hm'))).same fun v => ?_
    dsimp only [f]
    by_cases h : v.2 < m v.1
    · simp only [h, decide_true, ite_true, dite_true, harg_eq v.1 ⟨v.2, h⟩]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, dite_false]
  have hrem := Writes.remapStream hfields (hshift.add hfields.length) hf fun a w hw => by
    dsimp only [f]
    split
    · rename_i hlt; have := (arg a ⟨w, hlt⟩).isLt; omega
    · omega
  exact ⟨hg, hout, hrem⟩

theorem Counts.prefixGateSum {k : A → Nat} {m : ∀ a, Fin (k a) → Nat}
    {sub : ∀ a (i : Fin (k a)), BooleanCircuit (m a i)}
    (hk : Counts s k)
    (htab : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit (sub a i)))) :
    Counts s (fun a => ((List.finRange (k a)).map fun i => (sub a i).gateCount).sum) ∧
    Counts (rowInput s k) (fun z =>
      CircuitBody.prefixSum (fun t => if h : t < k z.1 then (sub z.1 ⟨t, h⟩).gateCount else 0) z.2.val) := by
  have hrowG : Counts (rowInput s k) (fun z => (sub z.1 z.2).gateCount) :=
    ((htab.row k).lookupFn (fun z => z.2) (Counts.column s k)).encodeCircuit_parts.1
  refine ⟨Counts.sum hk _ hrowG, ?_⟩
  let h := fun (z : Rows k) (t : Fin z.2.val) => (sub z.1 ⟨t.val, t.isLt.trans z.2.isLt⟩).gateCount
  have hsum : Counts (rowInput s k) (fun z => ((List.finRange z.2.val).map (h z)).sum) := by
    apply Counts.sum (Counts.column s k)
    have hsrc := (Writes.input s).row k |>.row (fun z : Rows k => z.2.val)
    have ht := Counts.column (rowInput s k) (fun z : Rows k => z.2.val)
    have hkey : Writes (rowInput (rowInput s k) (fun z : Rows k => z.2.val))
        (fun w => rowInput s k ⟨w.1.1, ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩⟩) := ht.unary.append hsrc
    exact hrowG.pull (fun (w : Rows (fun z : Rows k => z.2.val)) =>
      (⟨w.1.1, ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩⟩ : Rows k)) hkey
  refine hsum.same fun z => ?_
  have heq : CircuitBody.prefixSum (fun t => if ht : t < k z.1 then (sub z.1 ⟨t, ht⟩).gateCount else 0) z.2.val =
      CircuitBody.prefixSum (fun t => if ht : t < z.2.val then h z ⟨t, ht⟩ else 0) z.2.val := by
    suffices ∀ r ≤ z.2.val,
        CircuitBody.prefixSum (fun t => if ht : t < k z.1 then (sub z.1 ⟨t, ht⟩).gateCount else 0) r =
        CircuitBody.prefixSum (fun t => if ht : t < z.2.val then h z ⟨t, ht⟩ else 0) r from
      this _ le_rfl
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have h1 : r < z.2.val := hr
      have h2 : r < k z.1 := h1.trans z.2.isLt
      simp only [CircuitBody.prefixSum, h1, h2, dite_true, ih (Nat.le_of_succ_le hr)]
      rfl
  rw [heq, CircuitBody.prefixSum_eq_sum (h z)]

theorem Writes.embedFamily_parts {n : A → Nat} {B : ∀ a, CircuitBody (n a)}
    {k : A → Nat} {m : ∀ a, Fin (k a) → Nat}
    {sub : ∀ a (i : Fin (k a)), BooleanCircuit (m a i)}
    {arg : ∀ a (i : Fin (k a)), Fin (m a i) → Fin (n a + (B a).gateCount)}
    (argExt : A → Nat → Nat → Nat)
    (hn : Counts s n) (hBg : Counts s (fun a => (B a).gateCount))
    (hk : Counts s k) (hm : Counts (rowInput s k) (fun z => m z.1 z.2))
    (htab : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit (sub a i))))
    (harg : Counts (indexedWord (rowInput s k)) (fun v => argExt v.1.1 v.1.2.val v.2))
    (harg_eq : ∀ a (i : Fin (k a)) (j : Fin (m a i)), argExt a i.val j.val = (arg a i j).val) :
    Counts s (fun a => (B a |>.embedFamily (sub a) (arg a)).gateCount) ∧
    Counts (rowInput s k) (fun z => (B z.1 |>.embedFamilyOut (sub z.1) (arg z.1) z.2).val) ∧
    Writes s (fun a =>
      (List.finRange (k a)).flatMap fun r =>
        ReverseGame.remapStream (fun w => if h : w < m a r then (arg a r ⟨w, h⟩).val
            else (B a).embedFamilyOffset (sub a) r.val + (w - m a r))
          (encodeFields (fun j => encodeFormula ((sub a r).gate j)))) := by
  obtain ⟨htot, hpre⟩ := Counts.prefixGateSum hk htab
  have hbase := hn.add hBg
  have hoff : Counts (rowInput s k) (fun z => (B z.1).embedFamilyOffset (sub z.1) z.2.val) :=
    (hbase.row k).add hpre
  have hsubR : Writes (rowInput s k) (fun z => encodeCircuit (sub z.1 z.2)) :=
    (htab.row k).lookupFn (fun z => z.2) (Counts.column s k)
  obtain ⟨_, hoR, hfR⟩ := hsubR.encodeCircuit_parts
  have hargO := harg.pull (fun z : Rows k => (z, (sub z.1 z.2).output.val))
    (hoR.unary.append (Writes.input _))
  have hout : Counts (rowInput s k) (fun z => (B z.1 |>.embedFamilyOut (sub z.1) (arg z.1) z.2).val) := by
    refine (Counts.ite (hoR.lt hm) hargO (hoff.add (hoR.sub hm))).same fun z => ?_
    unfold CircuitBody.embedFamilyOut
    by_cases h : (sub z.1 z.2).output.val < m z.1 z.2
    · simp only [h, decide_true, ite_true, dite_true, harg_eq z.1 z.2 ⟨_, h⟩]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, dite_false]
  let f : Rows k → Nat → Nat := fun z w =>
    if h : w < m z.1 z.2 then (arg z.1 z.2 ⟨w, h⟩).val
    else (B z.1).embedFamilyOffset (sub z.1) z.2.val + (w - m z.1 z.2)
  have hf : Counts (indexedWord (rowInput s k)) (fun v => f v.1 v.2) := by
    have hw := Counts.index (rowInput s k)
    have hsrc := Writes.liftIndex (Writes.input (rowInput s k))
    have hm' := hm.pull Prod.fst hsrc
    have hoff' := hoff.pull Prod.fst hsrc
    refine (Counts.ite (hw.lt hm') harg (hoff'.add (hw.sub hm'))).same fun v => ?_
    dsimp only [f]
    by_cases h : v.2 < m v.1.1 v.1.2
    · simp only [h, decide_true, ite_true, dite_true, harg_eq v.1.1 v.1.2 ⟨v.2, h⟩]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, dite_false]
  have hremR := Writes.remapStream hfR (hoff.add hfR.length) hf fun z w hw => by
    dsimp only [f]
    split
    · rename_i hlt; have := (arg z.1 z.2 ⟨w, hlt⟩).isLt
      unfold CircuitBody.embedFamilyOffset; omega
    · omega
  refine ⟨(hBg.add htot).same fun a => (CircuitBody.embedFamily_gateCount _ _ _).symm,
    hout, Writes.rows hk _ hremR⟩

/-! ### R1 formula writers -/

theorem Writes.localLEFormula {q n : A → Nat} {G : ∀ a, CertificateVerifier.Signs (q a)}
    {i : ∀ a, Fin (q a)} (x y : ∀ a, Fin (q a) → UnboundedFormula (Fin (n a)))
    (hq : Counts s q) (hG : Writes s (fun a => encodeSigns (G a)))
    (hi : Counts s (fun a => (i a).val))
    (hx : Writes (rowInput s q) (fun z => encodeFormula (x z.1 z.2)))
    (hy : Writes (rowInput s q) (fun z => encodeFormula (y z.1 z.2))) :
    Writes s (fun a => encodeFormula (ReverseGame.localLEFormula (G a) (i a) (x a) (y a))) := by
  let iv := fun a => (i a).val
  apply Writes.formulaAll hi
  have hj := Counts.column s iv
  have hsrc := (Writes.input s).row iv
  have hkey : Writes (rowInput s iv) (fun z => rowInput s q ⟨z.1, ⟨z.2.val, z.2.isLt.trans (i z.1).isLt⟩⟩) :=
    hj.unary.append hsrc
  have hxj := hx.pull (fun (z : Rows iv) => (⟨z.1, ⟨z.2.val, z.2.isLt.trans (i z.1).isLt⟩⟩ : Rows q)) hkey
  have hyj := hy.pull (fun (z : Rows iv) => (⟨z.1, ⟨z.2.val, z.2.isLt.trans (i z.1).isLt⟩⟩ : Rows q)) hkey
  have hpos := Tests.signPos (i := fun z : Rows iv => i z.1) (j := fun z : Rows iv => z.2)
    (hq.row iv) (hG.row iv) (hi.row iv) hj
  have hneg := Tests.signNeg (i := fun z : Rows iv => i z.1) (j := fun z : Rows iv => z.2)
    (hq.row iv) (hG.row iv) (hi.row iv) hj
  have ht := Writes.formulaLiteral' (s := rowInput s iv) (n := fun z : Rows iv => n z.1) (fun _ => true) (Tests.fixed (rowInput s iv) true)
  exact Writes.formulaBoth
    ((Writes.branch hpos (Writes.formulaImplies hxj hyj) ht).eq fun z => by cases (G z.1).positive (i z.1) z.2 <;> rfl)
    ((Writes.branch hneg (Writes.formulaImplies hyj hxj) ht).eq fun z => by cases (G z.1).negative (i z.1) z.2 <;> rfl)

theorem Writes.compatFormula {q n : A → Nat} {G : ∀ a, CertificateVerifier.Signs (q a)}
    (x y : ∀ a, Fin (q a) → UnboundedFormula (Fin (n a)))
    (hq : Counts s q) (hG : Writes s (fun a => encodeSigns (G a)))
    (hx : Writes (rowInput s q) (fun z => encodeFormula (x z.1 z.2)))
    (hy : Writes (rowInput s q) (fun z => encodeFormula (y z.1 z.2))) :
    Writes s (fun a => encodeFormula (ReverseGame.compatFormula (G a) (x a) (y a))) := by
  apply Writes.formulaAll hq
  have hkey : Writes (rowInput (rowInput s q) (fun z => q z.1)) (fun w => rowInput s q ⟨w.1.1, w.2⟩) :=
    (Counts.column _ _).unary.append ((Writes.input s).row q |>.row _)
  have hloc := Writes.localLEFormula (i := fun z : Rows q => z.2)
    (fun z => x z.1) (fun z => y z.1)
    (hq.row q) (hG.row q) (Counts.column s q)
    (hx.pull (fun (w : Rows (fun z : Rows q => q z.1)) => (⟨w.1.1, w.2⟩ : Rows q)) hkey)
    (hy.pull (fun (w : Rows (fun z : Rows q => q z.1)) => (⟨w.1.1, w.2⟩ : Rows q)) hkey)
  exact Writes.formulaImplies hx (Writes.formulaImplies hloc hy)

theorem Writes.blocksBeforeFormula {q n : A → Nat} {G : ∀ a, CertificateVerifier.Signs (q a)}
    (u v u' v' : ∀ a, Fin (q a) → UnboundedFormula (Fin (n a)))
    (hq : Counts s q) (hG : Writes s (fun a => encodeSigns (G a)))
    (hu : Writes (rowInput s q) (fun z => encodeFormula (u z.1 z.2)))
    (hv : Writes (rowInput s q) (fun z => encodeFormula (v z.1 z.2)))
    (hu' : Writes (rowInput s q) (fun z => encodeFormula (u' z.1 z.2)))
    (hv' : Writes (rowInput s q) (fun z => encodeFormula (v' z.1 z.2))) :
    Writes s (fun a => encodeFormula (ReverseGame.blocksBeforeFormula (G a) (u a) (v a) (u' a) (v' a))) :=
  Writes.formulaBoth (Writes.formulaWordLt hq v u' hv hu')
    (Writes.formulaBoth
      (Writes.formulaBoth (Writes.compatFormula u u' hq hG hu hu') (Writes.compatFormula u v' hq hG hu hv'))
      (Writes.formulaBoth (Writes.compatFormula v u' hq hG hv hu') (Writes.compatFormula v v' hq hG hv hv')))

theorem Writes.encodeOfFormula {n : A → Nat} (hn : Counts s n)
    (p : ∀ a, UnboundedFormula (Fin (n a)))
    (hp : Writes s (fun a => encodeFormula (p a))) :
    Writes s (fun a => encodeCircuit (BooleanCircuit.ofFormula (p a))) :=
  ((Writes.fixed s (unary 1)).append (hn.unary.append hp)).eq fun a => by
    simp [encodeCircuit, BooleanCircuit.ofFormula, encodeFields, List.finRange_succ, List.append_assoc]

theorem Writes.blockEdgeCircuit {q : A → Nat} {G : ∀ a, CertificateVerifier.Signs (q a)}
    (hq : Counts s q) (hG : Writes s (fun a => encodeSigns (G a))) :
    Writes s (fun a => encodeCircuit (ReverseGame.blockEdgeCircuit (G a))) := by
  have hi := Counts.column s q
  have hqr := hq.row q
  let u : ∀ a, Fin (q a) → UnboundedFormula (Fin (2 * (2 * q a))) := fun _ i => .input ⟨i.val, by omega⟩
  let v : ∀ a, Fin (q a) → UnboundedFormula (Fin (2 * (2 * q a))) := fun a i => .input ⟨q a + i.val, by omega⟩
  let u' : ∀ a, Fin (q a) → UnboundedFormula (Fin (2 * (2 * q a))) := fun a i => .input ⟨2 * q a + i.val, by omega⟩
  let v' : ∀ a, Fin (q a) → UnboundedFormula (Fin (2 * (2 * q a))) := fun a i => .input ⟨3 * q a + i.val, by omega⟩
  have hu : Writes (rowInput s q) (fun z => encodeFormula (u z.1 z.2)) :=
    Writes.formulaInput (n := fun z : Rows q => 2 * (2 * q z.1)) (fun z => ⟨z.2.val, by omega⟩) hi
  have hv : Writes (rowInput s q) (fun z => encodeFormula (v z.1 z.2)) :=
    Writes.formulaInput (n := fun z : Rows q => 2 * (2 * q z.1)) (fun z => ⟨q z.1 + z.2.val, by omega⟩) (hqr.add hi)
  have hu' : Writes (rowInput s q) (fun z => encodeFormula (u' z.1 z.2)) :=
    Writes.formulaInput (n := fun z : Rows q => 2 * (2 * q z.1)) (fun z => ⟨2 * q z.1 + z.2.val, by omega⟩) (((Counts.constant _ 2).mul hqr).add hi)
  have hv' : Writes (rowInput s q) (fun z => encodeFormula (v' z.1 z.2)) :=
    Writes.formulaInput (n := fun z : Rows q => 2 * (2 * q z.1)) (fun z => ⟨3 * q z.1 + z.2.val, by omega⟩) (((Counts.constant _ 3).mul hqr).add hi)
  exact Writes.encodeOfFormula ((Counts.constant s 2).mul ((Counts.constant s 2).mul hq)) _
    (Writes.formulaNeg (Writes.formulaEither
      (Writes.blocksBeforeFormula u v u' v' hq hG hu hv hu' hv')
      (Writes.blocksBeforeFormula u' v' u v hq hG hu' hv' hu hv)))

theorem Writes.globalBlockValidFormula {q tot : A → Nat} {G : ∀ a, CertificateVerifier.Signs (q a)}
    (h gu gv : ∀ a, Fin (tot a)) (hqle : ∀ a, 2 * q a ≤ tot a)
    (hq : Counts s q) (hG : Writes s (fun a => encodeSigns (G a)))
    (hh : Counts s (fun a => (h a).val))
    (hgu : Counts s (fun a => (gu a).val))
    (hgv : Counts s (fun a => (gv a).val)) :
    Writes s (fun a => encodeFormula (ReverseGame.globalBlockValidFormula (G a) (h a) (gu a) (gv a) (hqle a))) := by
  have hi := Counts.column s q
  have hqr := hq.row q
  let u : ∀ a, Fin (q a) → UnboundedFormula (Fin (tot a)) := fun a i => .input ⟨i.val, by have := hqle a; omega⟩
  let v : ∀ a, Fin (q a) → UnboundedFormula (Fin (tot a)) := fun a i => .input ⟨q a + i.val, by have := hqle a; omega⟩
  have hu : Writes (rowInput s q) (fun z => encodeFormula (u z.1 z.2)) :=
    Writes.formulaInput (n := fun z : Rows q => tot z.1) (fun z => ⟨z.2.val, by have := hqle z.1; omega⟩) hi
  have hv : Writes (rowInput s q) (fun z => encodeFormula (v z.1 z.2)) :=
    Writes.formulaInput (n := fun z : Rows q => tot z.1) (fun z => ⟨q z.1 + z.2.val, by have := hqle z.1; omega⟩) (hqr.add hi)
  exact Writes.formulaBoth (Writes.formulaWordLt hq u v hu hv)
    (Writes.formulaBoth (Writes.compatFormula u v hq hG hu hv)
      (Writes.formulaBoth
        (Writes.formulaXor (Writes.formulaInput gu hgu) (Writes.formulaInput h hh))
        (Writes.formulaAgree (Writes.formulaInput gv hgv) (Writes.formulaInput h hh))))

/-! ### R1 polynomial-time `BitEmit` compilers -/

theorem opt_getD_branch {α : Type} (o : Option α) (d : α) (f : α → List Bool) :
    (if o.isSome = true then (o.map f).getD [] else f d) = f (o.getD d) := by
  cases o <;> rfl

theorem opt_match_branch {α : Type} (o : Option α) (d : α) (f : α → List Bool)
    (g : Option α → List Bool) (h0 : g none = []) (h1 : ∀ x, g (some x) = f x) :
    (if o.isSome = true then f (o.getD d) else []) = g o := by
  cases o with
  | none => exact h0.symm
  | some x => exact (h1 x).symm

theorem Writes.totalizeGraph {G : A → SuccinctGraph}
    (hb : Counts s (fun a => (G a).addrBits))
    (hv : Writes s (fun a => encodeCircuit (G a).valid))
    (he : Writes s (fun a => encodeCircuit (G a).edge)) :
    Writes s (fun a => encodeCircuit (ReverseGame.totalize (G a)).edge) := by
  let b := fun a => (G a).addrBits
  let n := fun a => 2 * (b a + 1)
  have hn : Counts s n := (Counts.constant s 2).mul (hb.add (Counts.constant s 1))
  let B0 := fun a => CircuitBody.empty (n a)
  let argVx : ∀ a, Fin (b a) → Fin (n a + (B0 a).gateCount) := fun a i => ⟨i.val + 1, by simp [B0, n]; omega⟩
  let B1 := fun a => (B0 a).embed (G a).valid (argVx a)
  let argVy : ∀ a, Fin (b a) → Fin (n a + (B1 a).gateCount) := fun a i => ⟨b a + 2 + i.val, by simp [B1, B0, n]; omega⟩
  let B2 := fun a => (B1 a).embed (G a).valid (argVy a)
  let argExy : ∀ a, Fin (2 * b a) → Fin (n a + (B2 a).gateCount) := fun a i =>
    ⟨if i.val < b a then i.val + 1 else b a + 2 + (i.val - b a), by simp [B2, B1, B0, n]; split <;> omega⟩
  let B3 := fun a => (B2 a).embed (G a).edge (argExy a)
  let argEyx : ∀ a, Fin (2 * b a) → Fin (n a + (B3 a).gateCount) := fun a i =>
    ⟨if i.val < b a then b a + 2 + i.val else i.val - b a + 1, by simp [B3, B2, B1, B0, n]; split <;> omega⟩
  let B4 := fun a => (B3 a).embed (G a).edge (argEyx a)
  have hwIdx := Counts.index s
  have hbIdx := hb.pull Prod.fst (Writes.liftIndex (Writes.input s))
  obtain ⟨hgv, hvx, hr1⟩ := Writes.embed_parts (shift := fun a => n a + (B0 a).gateCount) (arg := argVx)
    (fun _ w => w + 1) (hn.same fun _ => rfl) hb hv (hwIdx.add (Counts.constant _ 1)) (fun _ _ => rfl)
  have hsh1 : Counts s (fun a => n a + (B1 a).gateCount) := (hn.add hgv).same fun _ => by
    dsimp [B1, B0, CircuitBody.embed, CircuitBody.empty]; omega
  obtain ⟨_, hvy, hr2⟩ := Writes.embed_parts (shift := fun a => n a + (B1 a).gateCount) (arg := argVy)
    (fun a w => b a + 2 + w) hsh1 hb hv ((hbIdx.add (Counts.constant _ 2)).add hwIdx) (fun _ _ => rfl)
  have hsh2 : Counts s (fun a => n a + (B2 a).gateCount) := (hsh1.add hgv).same fun _ => by dsimp [B2, B1, B0, CircuitBody.embed]; omega
  obtain ⟨hge, hexy, hr3⟩ := Writes.embed_parts (shift := fun a => n a + (B2 a).gateCount) (arg := argExy)
    (fun a w => if w < b a then w + 1 else b a + 2 + (w - b a)) hsh2 ((Counts.constant s 2).mul hb) he
    ((Counts.ite (hwIdx.lt hbIdx) (hwIdx.add (Counts.constant _ 1)) ((hbIdx.add (Counts.constant _ 2)).add (hwIdx.sub hbIdx))).same fun v => by
      by_cases h : v.2 < (G v.1).addrBits <;> simp [b, h])
    (fun _ _ => rfl)
  have hsh3 : Counts s (fun a => n a + (B3 a).gateCount) := (hsh2.add hge).same fun _ => by dsimp [B3, B2, B1, B0, CircuitBody.embed]; omega
  obtain ⟨_, heyx, hr4⟩ := Writes.embed_parts (shift := fun a => n a + (B3 a).gateCount) (arg := argEyx)
    (fun a w => if w < b a then b a + 2 + w else w - b a + 1) hsh3 ((Counts.constant s 2).mul hb) he
    ((Counts.ite (hwIdx.lt hbIdx) ((hbIdx.add (Counts.constant _ 2)).add hwIdx) ((hwIdx.sub hbIdx).add (Counts.constant _ 1))).same fun v => by
      by_cases h : v.2 < (G v.1).addrBits <;> simp [b, h])
    (fun _ _ => rfl)
  let tot := fun a => n a + (B4 a).gateCount
  have htot : Counts s tot := (hsh3.add hge).same fun _ => by dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed]; omega
  have hgc : Counts s (fun a => (B4 a).gateCount + 1) :=
    (((hgv.add hgv).add (hge.add hge)).add (Counts.constant s 1)).same fun _ => by dsimp [B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; omega
  let p : ∀ a, UnboundedFormula (Fin (tot a)) := fun a =>
    totalizeFormula (b a) (tot a)
      ((B0 a).embedOut (G a).valid (argVx a)).val
      ((B1 a).embedOut (G a).valid (argVy a)).val
      ((B2 a).embedOut (G a).edge (argExy a)).val
      ((B3 a).embedOut (G a).edge (argEyx a)).val
      (by dsimp only [tot, n]; omega)
      (by have := ((B0 a).embedOut (G a).valid (argVx a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
      (by have := ((B1 a).embedOut (G a).valid (argVy a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
      (by have := ((B2 a).embedOut (G a).edge (argExy a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega)
      ((B3 a).embedOut (G a).edge (argEyx a)).isLt
  have hp : Writes s (fun a => encodeFormula (p a)) := by
    have hx := Writes.formulaInput (n := tot) (fun a => ⟨0, by dsimp [tot, n]; omega⟩) (Counts.constant s 0)
    have hy := Writes.formulaInput (n := tot) (fun a => ⟨b a + 1, by dsimp [tot, n]; omega⟩) (hb.add (Counts.constant s 1))
    have hbr := hb.row b; have hi := Counts.column s b
    have hdx := Writes.formulaBoth hx (Writes.formulaAll hb (n := tot) (fun a i => .neg (.input ⟨i.val + 1, by have := i.isLt; dsimp only [tot, n, b] at *; omega⟩))
      (Writes.formulaNeg (Writes.formulaInput (n := fun z : Rows b => tot z.1) (fun z => ⟨z.2.val + 1, by have := z.2.isLt; dsimp only [tot, n, b] at *; omega⟩) (hi.add (Counts.constant _ 1)))))
    have hdy := Writes.formulaBoth hy (Writes.formulaAll hb (n := tot) (fun a i => .neg (.input ⟨b a + 2 + i.val, by have := i.isLt; dsimp only [tot, n, b] at *; omega⟩))
      (Writes.formulaNeg (Writes.formulaInput (n := fun z : Rows b => tot z.1) (fun z => ⟨b z.1 + 2 + z.2.val, by have := z.2.isLt; dsimp only [tot, n, b] at *; omega⟩) ((hbr.add (Counts.constant _ 2)).add hi))))
    let wvx : ∀ a, Fin (tot a) := fun a => ⟨((B0 a).embedOut (G a).valid (argVx a)).val, by
      have := ((B0 a).embedOut (G a).valid (argVx a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega⟩
    let wvy : ∀ a, Fin (tot a) := fun a => ⟨((B1 a).embedOut (G a).valid (argVy a)).val, by
      have := ((B1 a).embedOut (G a).valid (argVy a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega⟩
    let wexy : ∀ a, Fin (tot a) := fun a => ⟨((B2 a).embedOut (G a).edge (argExy a)).val, by
      have := ((B2 a).embedOut (G a).edge (argExy a)).isLt; dsimp [tot, B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega⟩
    let weyx : ∀ a, Fin (tot a) := fun a => (B3 a).embedOut (G a).edge (argEyx a)
    have hgx := Writes.formulaEither (Writes.formulaBoth (Writes.formulaNeg hx) (Writes.formulaInput wvx hvx)) hdx
    have hgy := Writes.formulaEither (Writes.formulaBoth (Writes.formulaNeg hy) (Writes.formulaInput wvy hvy)) hdy
    exact Writes.formulaSelect (Writes.formulaBoth hgx hgy)
      (Writes.formulaSelect (Writes.formulaBoth (Writes.formulaNeg hx) (Writes.formulaNeg hy))
        (Writes.formulaEither (Writes.formulaInput wexy hexy) (Writes.formulaInput weyx heyx))
        (Writes.formulaLiteral' (n := tot) (fun _ => false) (Tests.fixed s false)))
      (Writes.formulaLiteral' (n := tot) (fun _ => true) (Tests.fixed s true))
  refine ((hgc.unary.append htot.unary).append ((((hr1.append hr2).append hr3).append hr4).append hp)).eq fun a => ?_
  unfold ReverseGame.totalize; dsimp only
  change _ = unary ((B4 a).gateCount + 1) ++ unary (tot a) ++
    encodeFields (fun i => encodeFormula (((B4 a).push (p a)).gate i))
  rw [CircuitBody.encodeFields_push, CircuitBody.encodeFields_embed, CircuitBody.encodeFields_embed,
      CircuitBody.encodeFields_embed, CircuitBody.encodeFields_embed]
  have he0 : encodeFields (fun i => encodeFormula ((B0 a).gate i)) = [] := rfl
  simp only [he0, List.nil_append, List.append_assoc]; rfl

private def dummyGraph : SuccinctGraph :=
  ⟨0, BooleanCircuit.constant 0 false, BooleanCircuit.constant 0 false⟩

theorem Computes.totalizeBits : Computes totalizeBits := by
  apply Writes.computes
  obtain ⟨hok, hb, hv, he⟩ := (Writes.input id).readGraph_parts
  let G : List Bool → SuccinctGraph := fun w => (readGraph w).getD dummyGraph
  have hbG : Counts id (fun w => (G w).addrBits) := hb.same fun w => by dsimp [G]; cases readGraph w <;> simp [dummyGraph]
  have hvG : Writes id (fun w => encodeCircuit (G w).valid) :=
    (Writes.branch hok hv (Writes.fixed id (encodeCircuit dummyGraph.valid))).eq fun w =>
      opt_getD_branch (readGraph w) dummyGraph (fun g => encodeCircuit g.valid)
  have heG : Writes id (fun w => encodeCircuit (G w).edge) :=
    (Writes.branch hok he (Writes.fixed id (encodeCircuit dummyGraph.edge))).eq fun w =>
      opt_getD_branch (readGraph w) dummyGraph (fun g => encodeCircuit g.edge)
  have htotE := Writes.totalizeGraph hbG hvG heG
  exact (Writes.branch hok ((hbG.add (Counts.constant id 1)).unary.append htotE) (Writes.fixed id [])).eq fun w => by
    unfold ReverseGame.totalizeBits
    exact opt_match_branch (readGraph w) dummyGraph (fun g => encodeTotalGraph (ReverseGame.totalize g))
      (fun o => match o with | some G => encodeTotalGraph (ReverseGame.totalize G) | none => []) rfl (fun _ => rfl)

private theorem Writes.blockPrefix_parts {q : A → Nat} {out : ∀ a, BooleanCircuit (q a)}
    (hq : Counts s q) (hout : Writes s (fun a => encodeCircuit (out a))) :
    let B0 := fun a => CircuitBody.empty (2 * q a)
    let B1 := fun a => (B0 a).push (.literal false)
    let z0 := fun a => (B0 a).lastWire (.literal false)
    let B2 := fun a => (B1 a).embed (out a) (fun _ => z0 a)
    let B3 := fun a => (B2 a).embed (out a) (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
    let B4 := fun a => (B3 a).embed (out a) (fun i => ⟨q a + i.val, by simp [B3, B2, B1, B0]; omega⟩)
    Counts s (fun a => (B4 a).gateCount) ∧
    Counts s (fun a => ((B1 a).embedOut (out a) (fun _ => z0 a)).val) ∧
    Counts s (fun a => ((B2 a).embedOut (out a) (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)).val) ∧
    Counts s (fun a => ((B3 a).embedOut (out a) (fun i => ⟨q a + i.val, by simp [B3, B2, B1, B0]; omega⟩)).val) ∧
    Writes s (fun a => encodeFields (fun i => encodeFormula ((B4 a).gate i))) := by
  intro B0 B1 z0 B2 B3 B4
  have h2q := (Counts.constant s 2).mul hq
  have hsh1 : Counts s (fun a => 2 * q a + (B1 a).gateCount) := h2q.add (Counts.constant s 1)
  have hwIdx := Counts.index s
  have hqIdx := hq.pull Prod.fst (Writes.liftIndex (Writes.input s))
  obtain ⟨hg, hhw, hr2⟩ := Writes.embed_parts (shift := fun a => 2 * q a + (B1 a).gateCount)
    (arg := fun a (_ : Fin (q a)) => z0 a) (fun a _ => 2 * q a)
    hsh1 hq hout ((Counts.constant _ 2).mul hqIdx) (fun _ _ => by simp [z0, B0, CircuitBody.lastWire])
  have hsh2 : Counts s (fun a => 2 * q a + (B2 a).gateCount) := (hsh1.add hg).same fun _ => by dsimp [B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega
  obtain ⟨_, hgu, hr3⟩ := Writes.embed_parts (shift := fun a => 2 * q a + (B2 a).gateCount)
    (arg := fun a (i : Fin (q a)) => ⟨i.val, by simp [B2, B1, B0]; omega⟩) (fun _ w => w)
    hsh2 hq hout hwIdx (fun _ _ => rfl)
  have hsh3 : Counts s (fun a => 2 * q a + (B3 a).gateCount) := (hsh2.add hg).same fun _ => by dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega
  obtain ⟨_, hgv, hr4⟩ := Writes.embed_parts (shift := fun a => 2 * q a + (B3 a).gateCount)
    (arg := fun a (i : Fin (q a)) => ⟨q a + i.val, by simp [B3, B2, B1, B0]; omega⟩) (fun a w => q a + w)
    hsh3 hq hout (hqIdx.add hwIdx) (fun _ _ => rfl)
  have hgc4 : Counts s (fun a => (B4 a).gateCount) :=
    (((Counts.constant s 1).add hg).add (hg.add hg)).same fun _ => by dsimp [B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega
  refine ⟨hgc4, hhw, hgu, hgv, ?_⟩
  refine ((((Writes.fixed s [false, false, false]).append hr2).append hr3).append hr4).eq fun a => ?_
  rw [CircuitBody.encodeFields_embed, CircuitBody.encodeFields_embed, CircuitBody.encodeFields_embed,
      CircuitBody.encodeFields_push]
  have he0 : encodeFields (fun i => encodeFormula ((B0 a).gate i)) = [] := rfl
  simp [he0, encodeFormula, List.append_assoc]

theorem Writes.compileGlobalBlockGraph {I : A → GlobalRankEncoding.Instance}
    (hq : Counts s (fun a => (I a).queries))
    (hG : Writes s (fun a => encodeSigns (I a).signs))
    (hout : Writes s (fun a => encodeCircuit (I a).outputCircuit)) :
    Writes s (fun a => encodeGraph (ReverseGame.compileGlobalBlockGraph (I a))) := by
  let q := fun a => (I a).queries
  let B0 := fun a => CircuitBody.empty (2 * q a)
  let B1 := fun a => (B0 a).push (.literal false)
  let z0 := fun a => (B0 a).lastWire (.literal false)
  let B2 := fun a => (B1 a).embed (I a).outputCircuit (fun _ => z0 a)
  let B3 := fun a => (B2 a).embed (I a).outputCircuit (fun i => ⟨i.val, by have := i.isLt; dsimp only [q, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩)
  let B4 := fun a => (B3 a).embed (I a).outputCircuit (fun i => ⟨q a + i.val, by have := i.isLt; dsimp only [q, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩)
  obtain ⟨hgc4, hhw, hgu, hgv, hf4⟩ := Writes.blockPrefix_parts hq hout
  have h2q := (Counts.constant s 2).mul hq
  let tot := fun a => 2 * q a + (B4 a).gateCount
  have htot : Counts s tot := h2q.add hgc4
  have hp := Writes.globalBlockValidFormula (tot := tot) (G := fun a => (I a).signs)
    (fun a => ((B1 a).embedOut (I a).outputCircuit (fun _ => z0 a)).castLE (by dsimp [tot, B4, B3, B2, CircuitBody.embed]; omega))
    (fun a => ((B2 a).embedOut (I a).outputCircuit (fun i => ⟨i.val, by have := i.isLt; dsimp only [q, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩)).castLE (by dsimp [tot, B4, B3, CircuitBody.embed]; omega))
    (fun a => (B3 a).embedOut (I a).outputCircuit (fun i => ⟨q a + i.val, by have := i.isLt; dsimp only [q, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩))
    (fun a => Nat.le_add_right (2 * q a) (B4 a).gateCount)
    hq hG hhw hgu hgv
  have hv := ((hgc4.add (Counts.constant s 1)).unary.append htot.unary).append (hf4.append hp)
  have hv' : Writes s (fun a => encodeCircuit (ReverseGame.compileGlobalBlockGraph (I a)).valid) := by
    refine hv.eq fun a => ?_
    unfold ReverseGame.compileGlobalBlockGraph
    change _ = unary ((B4 a).gateCount + 1) ++ unary (tot a) ++
      encodeFields (fun i => encodeFormula (((B4 a).push _).gate i))
    rw [CircuitBody.encodeFields_push, List.append_assoc]
  exact h2q.unary.append (hv'.pair (Writes.blockEdgeCircuit hq hG))

private def dummyGlobal : GlobalRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, BooleanCircuit.constant 0 false, 0⟩

theorem Computes.compileGlobalBlockGraphBits : Computes compileGlobalBlockGraphBits := by
  apply Writes.computes
  obtain ⟨hok, hq, hG, hout, _⟩ := (Writes.input id).readGlobalInstance_parts
  let I : List Bool → GlobalRankEncoding.Instance := fun w => (GlobalRankEncoding.readInstance w).getD dummyGlobal
  have hqI : Counts id (fun w => (I w).queries) := hq.same fun w => by dsimp [I]; cases GlobalRankEncoding.readInstance w <;> simp [dummyGlobal]
  have hGI : Writes id (fun w => encodeSigns (I w).signs) :=
    (Writes.branch hok hG (Writes.fixed id (encodeSigns dummyGlobal.signs))).eq fun w =>
      opt_getD_branch (GlobalRankEncoding.readInstance w) dummyGlobal (fun g => encodeSigns g.signs)
  have hoI : Writes id (fun w => encodeCircuit (I w).outputCircuit) :=
    (Writes.branch hok hout (Writes.fixed id (encodeCircuit dummyGlobal.outputCircuit))).eq fun w =>
      opt_getD_branch (GlobalRankEncoding.readInstance w) dummyGlobal (fun g => encodeCircuit g.outputCircuit)
  have hcomp := Writes.compileGlobalBlockGraph hqI hGI hoI
  exact (Writes.branch hok hcomp (Writes.fixed id [])).eq fun w => by
    unfold ReverseGame.compileGlobalBlockGraphBits
    exact opt_match_branch (GlobalRankEncoding.readInstance w) dummyGlobal
      (fun g => encodeGraph (ReverseGame.compileGlobalBlockGraph g))
      (fun o => match o with | some I => encodeGraph (ReverseGame.compileGlobalBlockGraph I) | none => []) rfl (fun _ => rfl)

theorem Writes.compileActualBlockGraph {I : A → ActualRankEncoding.Instance}
    (hq : Counts s (fun a => (I a).queries))
    (hG : Writes s (fun a => encodeSigns (I a).signs))
    (hloc : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit ((I a).localCircuit i))))
    (hout : Writes s (fun a => encodeCircuit (I a).outputCircuit)) :
    Writes s (fun a => encodeGraph (ReverseGame.compileActualBlockGraph (I a))) := by
  let q := fun a => (I a).queries
  let B0 := fun a => CircuitBody.empty (2 * q a)
  let B1 := fun a => (B0 a).push (.literal false)
  let z0 := fun a => (B0 a).lastWire (.literal false)
  let B2 := fun a => (B1 a).embed (I a).outputCircuit (fun _ => z0 a)
  let B3 := fun a => (B2 a).embed (I a).outputCircuit (fun i => ⟨i.val, by have := i.isLt; dsimp only [q, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩)
  let B4 := fun a => (B3 a).embed (I a).outputCircuit (fun i => ⟨q a + i.val, by have := i.isLt; dsimp only [q, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩)
  let argLu : ∀ a (i : Fin (q a)), Fin i.val → Fin (2 * q a + (B4 a).gateCount) :=
    fun _ i j => ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩
  let B5 := fun a => (B4 a).embedFamily (I a).localCircuit (argLu a)
  let argLv : ∀ a (i : Fin (q a)), Fin i.val → Fin (2 * q a + (B5 a).gateCount) :=
    fun a i j => ⟨q a + j.val, by have := j.isLt; have := i.isLt; omega⟩
  let B6 := fun a => (B5 a).embedFamily (I a).localCircuit (argLv a)
  obtain ⟨hgc4, hhw, hgu, hgv, hf4⟩ := Writes.blockPrefix_parts hq hout
  have h2q := (Counts.constant s 2).mul hq
  have hm := Counts.column s q
  have hjIdx := Counts.index (rowInput s q)
  have hqIdx := (hq.row q).pull Prod.fst (Writes.liftIndex (Writes.input (rowInput s q)))
  obtain ⟨hgc5, hlu, hf5⟩ := Writes.embedFamily_parts (B := B4) (sub := fun a => (I a).localCircuit)
    (arg := argLu) (fun _ _ w => w) h2q hgc4 hq hm hloc hjIdx (fun _ _ _ => rfl)
  obtain ⟨hgc6, hlv, hf6⟩ := Writes.embedFamily_parts (B := B5) (sub := fun a => (I a).localCircuit)
    (arg := argLv) (fun a _ w => q a + w) h2q hgc5 hq hm hloc (hqIdx.add hjIdx) (fun _ _ _ => rfl)
  let tot := fun a => 2 * q a + (B6 a).gateCount
  have htot : Counts s tot := h2q.add hgc6
  have h45 : ∀ a, (B4 a).gateCount ≤ (B5 a).gateCount := fun a => by
    change (B4 a).gateCount ≤ ((B4 a).embedFamilyAux _ _).val.gateCount
    rw [((B4 a).embedFamilyAux _ _).property]; omega
  have h56 : ∀ a, (B5 a).gateCount ≤ (B6 a).gateCount := fun a => by
    change (B5 a).gateCount ≤ ((B5 a).embedFamilyAux _ _).val.gateCount
    rw [((B5 a).embedFamilyAux _ _).property]; omega
  have hbase := Writes.globalBlockValidFormula (tot := tot) (G := fun a => (I a).signs)
    (fun a => ((B1 a).embedOut (I a).outputCircuit (fun _ => z0 a)).castLE (by
      have h24 : (B2 a).gateCount ≤ (B4 a).gateCount := by dsimp [B4, B3, CircuitBody.embed]; omega
      dsimp only [tot]; exact Nat.add_le_add_left (h24.trans ((h45 a).trans (h56 a))) _))
    (fun a => ((B2 a).embedOut (I a).outputCircuit (fun i => ⟨i.val, by have := i.isLt; dsimp only [q, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩)).castLE (by
      have h34 : (B3 a).gateCount ≤ (B4 a).gateCount := by dsimp [B4, CircuitBody.embed]; omega
      dsimp only [tot]; exact Nat.add_le_add_left (h34.trans ((h45 a).trans (h56 a))) _))
    (fun a => ((B3 a).embedOut (I a).outputCircuit (fun i => ⟨q a + i.val, by have := i.isLt; dsimp only [q, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at *; omega⟩)).castLE (by
      dsimp only [tot]; exact Nat.add_le_add_left ((h45 a).trans (h56 a)) _))
    (fun a => Nat.le_add_right (2 * q a) (B6 a).gateCount) hq hG hhw hgu hgv
  have hqr := hq.row q
  let certItem : ∀ a, Fin (q a) → UnboundedFormula (Fin (tot a)) := fun a i =>
    UnboundedFormula.both
      (ReverseGame.formulaImplies (.input ⟨i.val, by have := i.isLt; dsimp only [tot, q] at *; omega⟩)
        (.input ⟨((B4 a).embedFamilyOut (I a).localCircuit (argLu a) i).val,
          Nat.lt_of_lt_of_le ((B4 a).embedFamilyOut (I a).localCircuit (argLu a) i).isLt
            (Nat.add_le_add_left (h56 a) _)⟩))
      (ReverseGame.formulaImplies (.input ⟨q a + i.val, by have := i.isLt; dsimp only [tot, q] at *; omega⟩)
        (.input ((B5 a).embedFamilyOut (I a).localCircuit (argLv a) i)))
  have hcert := Writes.formulaAll hq (n := tot) certItem
    (Writes.formulaBoth
      (Writes.formulaImplies
        (Writes.formulaInput (n := fun z : Rows q => tot z.1) (fun z => ⟨z.2.val, by have := z.2.isLt; dsimp only [tot, q] at *; omega⟩) hm)
        (Writes.formulaInput (n := fun z : Rows q => tot z.1) (fun z => ⟨((B4 z.1).embedFamilyOut (I z.1).localCircuit (argLu z.1) z.2).val,
          Nat.lt_of_lt_of_le ((B4 z.1).embedFamilyOut (I z.1).localCircuit (argLu z.1) z.2).isLt
            (Nat.add_le_add_left (h56 z.1) _)⟩) hlu))
      (Writes.formulaImplies
        (Writes.formulaInput (n := fun z : Rows q => tot z.1) (fun z => ⟨q z.1 + z.2.val, by have := z.2.isLt; dsimp only [tot, q] at *; omega⟩) (hqr.add hm))
        (Writes.formulaInput (n := fun z : Rows q => tot z.1) (fun z => (B5 z.1).embedFamilyOut (I z.1).localCircuit (argLv z.1) z.2) hlv)))
  have hv := ((hgc6.add (Counts.constant s 1)).unary.append htot.unary).append
    (((hf4.append hf5).append hf6).append (Writes.formulaBoth hbase hcert))
  have hv' : Writes s (fun a => encodeCircuit (ReverseGame.compileActualBlockGraph (I a)).valid) := by
    refine hv.eq fun a => ?_
    unfold ReverseGame.compileActualBlockGraph
    change _ = unary ((B6 a).gateCount + 1) ++ unary (tot a) ++
      encodeFields (fun i => encodeFormula (((B6 a).push _).gate i))
    rw [CircuitBody.encodeFields_push,
        show encodeFields (fun i => encodeFormula ((B6 a).gate i)) =
            encodeFields (fun i => encodeFormula ((B5 a).gate i)) ++ _ from
          CircuitBody.encodeFields_embedFamily (B5 a) (I a).localCircuit (argLv a),
        show encodeFields (fun i => encodeFormula ((B5 a).gate i)) =
            encodeFields (fun i => encodeFormula ((B4 a).gate i)) ++ _ from
          CircuitBody.encodeFields_embedFamily (B4 a) (I a).localCircuit (argLu a)]
  exact h2q.unary.append (hv'.pair (Writes.blockEdgeCircuit hq hG))

private def dummyActual : ActualRankEncoding.Instance :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, BooleanCircuit.constant 0 false, 0⟩

theorem Computes.compileActualBlockGraphBits : Computes compileActualBlockGraphBits := by
  apply Writes.computes
  obtain ⟨hok, hq, hG, hloc, hout, _⟩ := (Writes.input id).readActualInstance_parts
  let I : List Bool → ActualRankEncoding.Instance := fun w => (ActualRankEncoding.readInstance w).getD dummyActual
  have hqI : Counts id (fun w => (I w).queries) := hq.same fun w => by dsimp [I]; cases ActualRankEncoding.readInstance w <;> simp [dummyActual]
  have hGI : Writes id (fun w => encodeSigns (I w).signs) :=
    (Writes.branch hok hG (Writes.fixed id (encodeSigns dummyActual.signs))).eq fun w =>
      opt_getD_branch (ActualRankEncoding.readInstance w) dummyActual (fun g => encodeSigns g.signs)
  have hlI : Writes id (fun w => BitEmit.table (List.ofFn fun i => encodeCircuit ((I w).localCircuit i))) :=
    (Writes.branch hok hloc (Writes.fixed id [])).eq fun w =>
      opt_getD_branch (ActualRankEncoding.readInstance w) dummyActual
        (fun g => BitEmit.table (List.ofFn fun i => encodeCircuit (g.localCircuit i)))
  have hoI : Writes id (fun w => encodeCircuit (I w).outputCircuit) :=
    (Writes.branch hok hout (Writes.fixed id (encodeCircuit dummyActual.outputCircuit))).eq fun w =>
      opt_getD_branch (ActualRankEncoding.readInstance w) dummyActual (fun g => encodeCircuit g.outputCircuit)
  have hcomp := Writes.compileActualBlockGraph hqI hGI hlI hoI
  exact (Writes.branch hok hcomp (Writes.fixed id [])).eq fun w => by
    unfold ReverseGame.compileActualBlockGraphBits
    exact opt_match_branch (ActualRankEncoding.readInstance w) dummyActual
      (fun g => encodeGraph (ReverseGame.compileActualBlockGraph g))
      (fun o => match o with | some I => encodeGraph (ReverseGame.compileActualBlockGraph I) | none => []) rfl (fun _ => rfl)

theorem Computes.compileGlobalTotalBlockGraphBits :
    Computes (fun w => ReverseGame.totalizeBits (ReverseGame.compileGlobalBlockGraphBits w)) :=
  Writes.computes ((Writes.from_function Computes.compileGlobalBlockGraphBits id).map Computes.totalizeBits)

end NPOracle.BitEmit
