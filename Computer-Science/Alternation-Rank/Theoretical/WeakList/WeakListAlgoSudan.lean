import Theoretical.WeakList.WeakListAlgoCZ

namespace NPOracle.WeakList

open BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
open SATQueryCertificate ThresholdEncoding TodaExistential.Timed

section BivarAndSudanWriters

private abbrev bOps (h : Nat) (m : Coefficients h) := RingOps.ofBinary h m

private theorem encOpt_match_eq {α : Type} (enc : α → List Bool) (dflt : α)
    (o : Option α) (g : α → List Bool) (hnone : List Bool) :
    (if (o.map enc).isSome = true then g (o.getD dflt) else hnone) =
      match o with | none => hnone | some x => g x := by cases o <;> rfl

private theorem encOpt_filter_eq {α : Type} (w : Nat) (encA : α → List Bool)
    (dflt : α) (o : Option α) (p : α → Bool) :
    (if ((o.map encA).isSome && p (o.getD dflt)) = true then encOpt w (o.map encA)
     else encOpt w none) =
      encOpt w ((match o with | none => none | some x => if p x = true then some x else none).map encA) := by
  cases o with
  | none => rfl
  | some x => simp only [Option.map_some, Option.isSome_some, Bool.true_and, Option.getD_some]; cases p x <;> rfl

private theorem encOpt_pair_unique_eq {α β : Type} (w : Nat) (encA : α → List Bool) (encB : β → List Bool)
    (dflt : α) (c0 c1 : Option α) (g : α → β) :
    (if ((c0.map encA).isSome && !(c1.map encA).isSome) = true then encOpt w (some (encB (g (c0.getD dflt))))
     else encOpt w none) =
      encOpt w (Option.map encB (Option.casesOn c0 none fun p => Option.casesOn c1 (some (g p)) fun _ => none)) := by
  cases c0 <;> cases c1 <;> rfl

theorem encFieldMat_getD {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {m n : A → Nat}
    (hm : Counts s m) (hn : Counts s n)
    {M : ∀ a, Fin (m a) → Fin (n a) → Coefficients (ctx.h a)}
    (hM : Writes s (fun a => encFieldMat (M a)))
    {r c : A → Nat} (hr : Counts s r) (hc : Counts s c) :
    Writes s (fun a => encField (if h : r a < m a ∧ c a < n a then M a ⟨r a, h.1⟩ ⟨c a, h.2⟩ else fun _ => 0)) := by
  let P (a : A) := r a < m a ∧ c a < n a
  have hcond : Tests s (fun a => decide (P a)) :=
    (Tests.and (Counts.lt hr hm) (Counts.lt hc hn)).same fun a => by simp [P, Bool.decide_and]
  refine Writes.decideCases hcond ?_ ?_
  · refine (encFieldMat_get (ctx.reindex (Subtype.val : {a : A // P a} → A))
      (Writes.reindex hn Subtype.val) (Writes.reindex hM Subtype.val)
      (fun z => ⟨r z.1, z.2.1⟩) (Writes.reindex hr Subtype.val)
      (fun z => ⟨c z.1, z.2.2⟩) (Writes.reindex hc Subtype.val)).eq fun z => ?_
    change encField (M z.1 ⟨r z.1, z.2.1⟩ ⟨c z.1, z.2.2⟩) = _
    rw [dite_eq_left z.2]
  · refine (fast_zero_writer (ctx.reindex (Subtype.val : {a : A // ¬ P a} → A))).eq fun z => ?_
    change encField (fun _ => 0) = _
    rw [dite_eq_right z.2]; rfl

theorem encSudanNode_zero_eq (h D K L : Nat) :
    encSudanNode (fun (_ : Fin (D + 1)) (_ : Fin h) => (0 : ZMod 2),
      fun (_ : Fin K) (_ : Fin L) (_ : Fin h) => (0 : ZMod 2)) =
      List.replicate ((D + 1) * h + K * (L * h)) false := by
  simp only [encSudanNode, encFieldVec_zero_eq, encFieldMat_zero_eq, List.replicate_add]

theorem bivarHornerStep_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {K L j : A → Nat}
    (hK : Counts s K) (hL : Counts s L) (hj : Counts s j)
    {P acc : ∀ a, Bivar (Coefficients (ctx.h a)) (K a) (L a)}
    {b : ∀ a, Coefficients (ctx.h a)}
    (hP : Writes s (fun a => encFieldMat (P a)))
    (hb : Writes s (fun a => encField (b a)))
    (hacc : Writes s (fun a => encFieldMat (acc a))) :
    Writes s (fun a => encFieldMat (bivarHornerStep (bOps (ctx.h a) (ctx.modulus a)) (P a) (j a) (b a) (acc a))) := by
  refine Writes.encVec_w hK _ ?_
  refine Writes.encVec_w (Counts.row hL K) _ ?_
  let r2 := fun z : Rows K => L z.1
  let ctx2 := (ctx.row K).row r2
  have hK2 := Counts.row (Counts.row hK K) r2
  have hL2 := Counts.row (Counts.row hL K) r2
  have hj2 := Counts.row (Counts.row hj K) r2
  have hi2 := Counts.row (Counts.column s K) r2
  have hk2 := Counts.column (rowInput s K) r2
  have hP2 := (hP.row K).row r2
  have hacc2 := (hacc.row K).row r2
  have hPij := encFieldMat_getD ctx2 hK2 hL2 hP2 hi2 hj2
  have hbase : Writes (rowInput (rowInput s K) r2) (fun w => encField
      (if hj : j w.1.1 < L w.1.1 ∧ w.2.val = 0 then P w.1.1 w.1.2 ⟨j w.1.1, hj.1⟩ else fun _ => 0)) :=
    (Writes.branch (Tests.and (Counts.lt hj2 hL2) (Counts.equal hk2 (Counts.constant _ 0)))
      hPij (fast_zero_writer ctx2)).eq fun w => by
      dsimp only [ctx2, BinaryCtx.row]
      by_cases hc : j w.1.1 < L w.1.1 ∧ w.2.val = 0
      · have hlt : w.1.2.val < K w.1.1 ∧ j w.1.1 < L w.1.1 := ⟨w.1.2.isLt, hc.1⟩
        split_ifs <;> first | rfl | exact (by simp_all : False).elim
      · split_ifs <;> first | rfl | exact (by simp_all : False).elim
  have haik := encFieldMat_get ctx2 hL2 hacc2 (fun w => w.1.2) hi2 (fun w => w.2) hk2
  have hlin := fast_multiply_writer ctx2 ((hb.row K).row r2) haik
  have hprev := encFieldMat_getD ctx2 hK2 hL2 hacc2
    (Counts.sub hi2 (Counts.constant _ 1)) (Counts.sub hk2 (Counts.constant _ 1))
  have hsh : Writes (rowInput (rowInput s K) r2) (fun w => encField
      (if hs : 1 ≤ w.1.2.val ∧ 1 ≤ w.2.val then
        acc w.1.1 ⟨w.1.2.val - 1, by have h1 : w.1.2.val < K w.1.1 := w.1.2.isLt; omega⟩
          ⟨w.2.val - 1, by have h2 : w.2.val < L w.1.1 := w.2.isLt; omega⟩ else fun _ => 0)) :=
    (Writes.branch (Tests.and (Counts.le (Counts.constant _ 1) hi2) (Counts.le (Counts.constant _ 1) hk2))
      hprev (fast_zero_writer ctx2)).eq fun w => by
      dsimp only [ctx2, BinaryCtx.row]
      have h1 : w.1.2.val < K w.1.1 := w.1.2.isLt
      have h2 : w.2.val < L w.1.1 := w.2.isLt
      split_ifs <;> first | rfl | (simp_all; try omega)
  exact (fast_add_writer ctx2 hbase (fast_add_writer ctx2 hlin hsh)).eq fun _ => rfl

theorem bivarShift_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {K L : A → Nat}
    (hK : Counts s K) (hL : Counts s L)
    {P : ∀ a, Bivar (Coefficients (ctx.h a)) (K a) (L a)}
    {b : ∀ a, Coefficients (ctx.h a)}
    (hP : Writes s (fun a => encFieldMat (P a)))
    (hb : Writes s (fun a => encField (b a))) :
    Writes s (fun a => encFieldMat (bivarShift (bOps (ctx.h a) (ctx.modulus a)) (P a) (b a))) := by
  let st (a : A) (k : Nat) := encFieldMat (bivarShiftIter (bOps (ctx.h a) (ctx.modulus a)) (P a) (b a) k)
  have hinit : Writes s (fun a => st a 0) :=
    (Writes.zeros (Counts.mul hK (Counts.mul hL ctx.hh))).eq fun a => (encFieldMat_zero_eq _ _ _).symm
  refine Writes.countdown hL st hinit ?_ fun _ _ _ => by simp only [st, encFieldMat_length]; exact le_rfl
  intro u src left cur
  refine (bivarHornerStep_writer (ctx.pull Sigma.fst src) (Counts.pull hK Sigma.fst src)
    (Counts.pull hL Sigma.fst src) left (hP.pull Sigma.fst src) (hb.pull Sigma.fst src) cur).eq fun z => ?_
  change encFieldMat (bivarHornerStep _ _ (L z.1 - (z.2.val + 1)) _ _) =
    encFieldMat (bivarHornerStep _ _ (L z.1 - 1 - z.2.val) _ _)
  rw [show L z.1 - (z.2.val + 1) = L z.1 - 1 - z.2.val by omega]; rfl

theorem bivarEvalY_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {K L : A → Nat}
    (hK : Counts s K) (hL : Counts s L)
    {P : ∀ a, Bivar (Coefficients (ctx.h a)) (K a) (L a)}
    {b : ∀ a, Coefficients (ctx.h a)}
    (hP : Writes s (fun a => encFieldMat (P a)))
    (hb : Writes s (fun a => encField (b a))) :
    Writes s (fun a => encFieldVec (bivarEvalY (bOps (ctx.h a) (ctx.modulus a)) (P a) (b a))) := by
  refine Writes.encVec_w hK _ ?_
  have hrow := encFieldMat_row (ctx.row K) (Counts.row hL K) (hP.row K) (fun z => z.2) (Counts.column s K)
  exact polyEval_writer (ctx.row K) (Counts.row hL K) hrow (hb.row K)

theorem bivarMinT_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {K L : A → Nat}
    (hK : Counts s K) (hL : Counts s L)
    {P : ∀ a, Bivar (Coefficients (ctx.h a)) (K a) (L a)}
    (hP : Writes s (fun a => encFieldMat (P a))) :
    Counts s (fun a => bivarMinT (bOps (ctx.h a) (ctx.modulus a)) (P a)) := by
  refine Counts.findFirst_w hK _ ?_
  have hrow := encFieldMat_row (ctx.row K) (Counts.row hL K) (hP.row K) (fun z => z.2) (Counts.column s K)
  exact Counts.lt (firstNonzero_writer (ctx.row K) (Counts.row hL K) hrow) (Counts.row hL K)

theorem bivarStripT_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {K L : A → Nat}
    (hK : Counts s K) (hL : Counts s L)
    {P : ∀ a, Bivar (Coefficients (ctx.h a)) (K a) (L a)}
    (hP : Writes s (fun a => encFieldMat (P a))) :
    Writes s (fun a => encFieldMat (bivarStripT (bOps (ctx.h a) (ctx.modulus a)) (P a))) := by
  have he := bivarMinT_writer ctx hK hL hP
  refine Writes.encVec_w hK _ ?_
  refine Writes.encVec_w (Counts.row hL K) _ ?_
  let r2 := fun z : Rows K => L z.1
  let ctx2 := (ctx.row K).row r2
  have hidx := Counts.add (Counts.row (Counts.column s K) r2) (Counts.row (Counts.row he K) r2)
  refine (encFieldMat_getD ctx2 (Counts.row (Counts.row hK K) r2) (Counts.row (Counts.row hL K) r2)
    ((hP.row K).row r2) hidx (Counts.column (rowInput s K) r2)).eq fun w => ?_
  unfold bivarStripT; dsimp only [ctx2, BinaryCtx.row]
  have hw2 : w.2.val < L w.1.1 := w.2.isLt
  split_ifs <;> first | rfl | (simp_all; try omega)

theorem bivarConstT_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {K L : A → Nat}
    (hK : Counts s K) (hL : Counts s L)
    {P : ∀ a, Bivar (Coefficients (ctx.h a)) (K a) (L a)}
    (hP : Writes s (fun a => encFieldMat (P a))) :
    Writes s (fun a => encFieldVec (bivarConstT (bOps (ctx.h a) (ctx.modulus a)) (P a))) := by
  refine Writes.encVec_w hL _ ?_
  refine (encFieldMat_getD (ctx.row L) (Counts.row hK L) (Counts.row hL L) (hP.row L)
    (Counts.constant _ 0) (Counts.column s L)).eq fun z => ?_
  unfold bivarConstT; dsimp only [BinaryCtx.row]
  have hz2 : z.2.val < L z.1 := z.2.isLt
  split_ifs <;> first | rfl | (simp_all; try omega)

theorem setCoeff_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {N d : A → Nat}
    (hN : Counts s N) (hd : Counts s d)
    {v : ∀ a, Fin (N a) → Coefficients (ctx.h a)}
    {b : ∀ a, Coefficients (ctx.h a)}
    (hv : Writes s (fun a => encFieldVec (v a)))
    (hb : Writes s (fun a => encField (b a))) :
    Writes s (fun a => encFieldVec (setCoeff (v a) (d a) (b a))) := by
  refine Writes.encVec_w hN _ ?_
  have hi := Counts.column s N
  refine (Writes.branch (Counts.equal hi (Counts.row hd N)) (hb.row N)
    (encFieldVec_get (ctx.row N) (hv.row N) (fun z => z.2) hi)).eq fun z => ?_
  unfold setCoeff; dsimp only [BinaryCtx.row]; split_ifs <;> first | rfl | (simp_all)

theorem sudanStep_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {D K L cap t d : A → Nat}
    (hD : Counts s D) (hK : Counts s K) (hL : Counts s L) (hcap : Counts s cap) (ht : Counts s t) (hd : Counts s d)
    {rs : ∀ a, Fin (t a) → Coefficients (ctx.h a)}
    {nodes : ∀ a, Fin (cap a) → Option (SudanNode (Coefficients (ctx.h a)) (D a) (K a) (L a))}
    (hrs : Writes s (fun a => encFieldVec (rs a)))
    (hnodes : Writes s (fun a => encOptVec ((D a + 1) * ctx.h a + K a * (L a * ctx.h a)) encSudanNode (nodes a))) :
    Writes s (fun a => encOptVec ((D a + 1) * ctx.h a + K a * (L a * ctx.h a)) encSudanNode
      (sudanStep (bOps (ctx.h a) (ctx.modulus a)) (ctx.h a) (rs a) (d a) (nodes a))) := by
  let nw (a : A) := (D a + 1) * ctx.h a + K a * (L a * ctx.h a)
  let hD1 := Counts.add hD (Counts.constant s 1)
  have hnw : Counts s nw := Counts.add (Counts.mul hD1 ctx.hh) (Counts.mul hK (Counts.mul hL ctx.hh))
  let tot (a : A) := cap a * L a
  have htot := Counts.mul hcap hL
  refine Writes.compactOpt_w (fun _ => encSudanNode) (fun _ _ => encSudanNode_length _) htot hcap hnw ?_
  refine Writes.encVec_w htot _ ?_
  let ctx1 := ctx.row tot
  have hD1r := Counts.row hD1 tot
  have hK1 := Counts.row hK tot
  have hL1 := Counts.row hL tot
  have hnw1 := Counts.row hnw tot
  have hidx := Counts.column s tot
  have hLpos : ∀ z : Rows tot, 0 < L z.1 := fun z => Nat.pos_of_ne_zero fun hz => by
    have := z.2.isLt; simp [tot, hz] at this
  have hslot := encOptVec_get_w (fun _ => encSudanNode) (fun _ _ => encSudanNode_length _) hnw1
    (hnodes.row tot) (fun z => ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩)
    (Counts.div hidx hL1)
  let dflt : ∀ z : Rows tot, SudanNode (Coefficients (ctx.h z.1)) (D z.1) (K z.1) (L z.1) :=
    fun _ => (fun _ _ => 0, fun _ _ _ => 0)
  have hnd := encOpt_getD_w (fun _ => encSudanNode) dflt (fun z => encSudanNode_zero_eq _ _ _ _) hslot
  have hprefW := Counts.mul hD1r ctx1.hh
  have hpref : Writes (rowInput s tot) (fun z => encFieldVec ((nodes z.1 ⟨z.2.val / L z.1,
      (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩).getD (dflt z)).1) :=
    (hnd.take hprefW).eq fun _ => List.take_left' (encFieldVec_length _)
  have hmat : Writes (rowInput s tot) (fun z => encFieldMat ((nodes z.1 ⟨z.2.val / L z.1,
      (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩).getD (dflt z)).2) :=
    (hnd.drop hprefW).eq fun _ => List.drop_left' (encFieldVec_length _)
  have hroots := czRoots_writer ctx1 hL1 (Counts.row ht tot) (hrs.row tot) (bivarConstT_writer ctx1 hK1 hL1 hmat)
  have hrslot := encOptVec_get_w (fun _ => encField) (fun _ _ => encField_length _) ctx1.hh hroots
    (fun z => ⟨z.2.val % L z.1, Nat.mod_lt _ (hLpos z)⟩) (Counts.mod hidx hL1)
  have hb := encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun z => encField_zero_eq _) hrslot
  have hP' := bivarStripT_writer ctx1 hK1 hL1 (bivarShift_writer ctx1 hK1 hL1 hmat hb)
  have hok := Tests.and (Counts.lt (bivarMinT_writer ctx1 hK1 hL1 hP') hK1)
    (Counts.le (Counts.constant _ 2) (polyLen_writer ctx1 hL1 (bivarConstT_writer ctx1 hK1 hL1 hP')))
  have hnew := (setCoeff_writer ctx1 hD1r (Counts.row hd tot) hpref hb).append hP'
  have hinner := Writes.branch hok (Writes.encOpt_some (w := fun z => nw z.1) hnew) (Writes.encOpt_none hnw1)
  have houter := Writes.branch (Writes.encOpt_isSome hrslot) hinner (Writes.encOpt_none hnw1)
  refine (Writes.branch (Writes.encOpt_isSome hslot) houter (Writes.encOpt_none hnw1)).eq fun z => ?_
  let R := RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)
  have haux : ∀ (o : Option (SudanNode (Coefficients (ctx.h z.1)) (D z.1) (K z.1) (L z.1)))
      (rs0 : Fin (t z.1) → Coefficients (ctx.h z.1)) (v : Fin (L z.1)),
      (if (o.map encSudanNode).isSome = true then
        let nd := o.getD (dflt z)
        let r0 := czRoots R (ctx.h z.1) rs0 (bivarConstT R nd.2) v
        if (r0.map encField).isSome = true then
          let b := r0.getD (fun _ => 0)
          let P' := bivarStripT R (bivarShift R nd.2 b)
          if (decide (bivarMinT R P' < K z.1) && decide (2 ≤ polyLen R (bivarConstT R P'))) = true then
            encOpt (nw z.1) (some (encFieldVec (setCoeff nd.1 (d z.1) b) ++ encFieldMat P'))
          else encOpt (nw z.1) none
        else encOpt (nw z.1) none
       else encOpt (nw z.1) none) =
      encOpt (nw z.1) ((match o with
        | none => none
        | some nd =>
          match czRoots R (ctx.h z.1) rs0 (bivarConstT R nd.2) v with
          | none => none
          | some b =>
            let P' := bivarStripT R (bivarShift R nd.2 b)
            if bivarMinT R P' < K z.1 ∧ 2 ≤ polyLen R (bivarConstT R P') then
              some (setCoeff nd.1 (d z.1) b, P')
            else none).map encSudanNode) := by
    intro o rs0 v; cases o with
    | none => rfl
    | some nd =>
      dsimp only [Option.map_some, Option.isSome_some, Option.getD_some]
      cases czRoots R (ctx.h z.1) rs0 (bivarConstT R nd.2) v with
      | none => rfl
      | some b =>
        dsimp only [Option.map_some, Option.isSome_some, Option.getD_some, ↓reduceIte]
        by_cases h1 : bivarMinT R (bivarStripT R (bivarShift R nd.2 b)) < K z.1
        · by_cases h2 : 2 ≤ polyLen R (bivarConstT R (bivarStripT R (bivarShift R nd.2 b)))
          · simp only [Bool.and_self, ↓reduceIte, h1, h2, and_self]; rfl
          · simp only [decide_eq_true h1, ↓reduceIte, h2, and_false]; rfl
        · simp only [↓reduceIte, h1, false_and]; rfl
  refine (haux (nodes z.1 ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩)
    (rs z.1) ⟨z.2.val % L z.1, Nat.mod_lt _ (hLpos z)⟩).trans ?_
  dsimp only [nw, R, bOps]
  cases h1 : nodes z.1 ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩ with
  | none => simp
  | some nd =>
    simp only
    cases h2 : czRoots (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (ctx.h z.1) (rs z.1)
        (bivarConstT (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) nd.2)
        ⟨z.2.val % L z.1, Nat.mod_lt _ (hLpos z)⟩ with
    | none => simp
    | some b => simp

theorem sudanExtract_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {D K L cap t : A → Nat}
    (hD : Counts s D) (hK : Counts s K) (hL : Counts s L) (hcap : Counts s cap) (ht : Counts s t)
    {rs : ∀ a, Fin (t a) → Coefficients (ctx.h a)}
    {P : ∀ a, Bivar (Coefficients (ctx.h a)) (K a) (L a)}
    (hrs : Writes s (fun a => encFieldVec (rs a)))
    (hP : Writes s (fun a => encFieldMat (P a))) :
    Writes s (fun a => encOptVec ((D a + 1) * ctx.h a) encFieldVec
      (sudanExtract (bOps (ctx.h a) (ctx.modulus a)) (D := D a) (cap := cap a) (ctx.h a) (rs a) (P a))) := by
  let R (a : A) := bOps (ctx.h a) (ctx.modulus a)
  let hD1 := Counts.add hD (Counts.constant s 1)
  let pw (a : A) := (D a + 1) * ctx.h a
  let nw (a : A) := (D a + 1) * ctx.h a + K a * (L a * ctx.h a)
  have hpw := Counts.mul hD1 ctx.hh
  have hnw := Counts.add hpw (Counts.mul hK (Counts.mul hL ctx.hh))
  let P0 (a : A) := bivarStripT (R a) (P a)
  have hP0 := bivarStripT_writer ctx hK hL hP
  let init (a : A) : Fin (cap a) → Option (SudanNode (Coefficients (ctx.h a)) (D a) (K a) (L a)) := fun i =>
    if i.val = 0 ∧ bivarMinT (R a) (P0 a) < K a ∧ 2 ≤ polyLen (R a) (bivarConstT (R a) (P0 a)) then
      some (fun _ => (R a).zero, P0 a)
    else none
  have hok0 := Tests.and (Counts.lt (bivarMinT_writer ctx hK hL hP0) hK)
    (Counts.le (Counts.constant s 2) (polyLen_writer ctx hL (bivarConstT_writer ctx hK hL hP0)))
  have hinit : Writes s (fun a => encOptVec (nw a) encSudanNode (init a)) := by
    refine Writes.encVec_w hcap _ ?_
    have hc := Tests.and ((Counts.column s cap).equal (Counts.constant _ 0)) (hok0.row cap)
    have hzeroPref := (Writes.zeros (Counts.row hpw cap)).eq fun z =>
      (encFieldVec_zero_eq (ctx.h z.1) (D z.1 + 1)).symm
    refine (Writes.branch hc (Writes.encOpt_some (w := fun z => nw z.1) (hzeroPref.append (hP0.row cap)))
      (Writes.encOpt_none (Counts.row hnw cap))).eq fun z => ?_
    unfold init; dsimp only [R, P0]
    split_ifs <;> first | rfl | (simp_all [Bool.and_eq_true])
  let st (a : A) (k : Nat) := encOptVec (nw a) encSudanNode (sudanIter (R a) (ctx.h a) (rs a) (init a) k)
  have hleaves : Writes s (fun a => st a (D a)) := by
    refine Writes.boundedSteps hD (Counts.mul hcap (Counts.add hnw (Counts.constant s 1))) st hinit ?_ fun a _ _ =>
      (encOptVec_length (nw a) encSudanNode (fun _ => encSudanNode_length _) _).le
    intro u src idx cur
    exact sudanStep_writer (ctx.pull Sigma.fst src) (Counts.pull hD Sigma.fst src)
      (Counts.pull hK Sigma.fst src) (Counts.pull hL Sigma.fst src) (Counts.pull hcap Sigma.fst src)
      (Counts.pull ht Sigma.fst src) idx (hrs.pull Sigma.fst src) cur
  let tot (a : A) := cap a * L a
  refine Writes.compactOpt_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) (Counts.mul hcap hL) hcap hpw ?_
  refine Writes.encVec_w (Counts.mul hcap hL) _ ?_
  let ctx1 := ctx.row tot
  have hD1r := Counts.row hD1 tot
  have hK1 := Counts.row hK tot
  have hL1 := Counts.row hL tot
  have hpw1 := Counts.row hpw tot
  have hidx := Counts.column s tot
  have hLpos : ∀ z : Rows tot, 0 < L z.1 := fun z => Nat.pos_of_ne_zero fun hz => by
    have := z.2.isLt; simp [tot, hz] at this
  have hslot := encOptVec_get_w (fun _ => encSudanNode) (fun _ _ => encSudanNode_length _) (Counts.row hnw tot)
    (hleaves.row tot) (fun z => ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩)
    (Counts.div hidx hL1)
  let dflt : ∀ z : Rows tot, SudanNode (Coefficients (ctx.h z.1)) (D z.1) (K z.1) (L z.1) :=
    fun _ => (fun _ _ => 0, fun _ _ _ => 0)
  have hnd := encOpt_getD_w (fun _ => encSudanNode) dflt (fun z => encSudanNode_zero_eq _ _ _ _) hslot
  have hpref : Writes (rowInput s tot) (fun z => encFieldVec ((sudanIter (R z.1) (ctx.h z.1) (rs z.1) (init z.1) (D z.1)
      ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩).getD (dflt z)).1) :=
    (hnd.take hpw1).eq fun _ => List.take_left' (encFieldVec_length _)
  have hmat : Writes (rowInput s tot) (fun z => encFieldMat ((sudanIter (R z.1) (ctx.h z.1) (rs z.1) (init z.1) (D z.1)
      ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩).getD (dflt z)).2) :=
    (hnd.drop hpw1).eq fun _ => List.drop_left' (encFieldVec_length _)
  have hroots := czRoots_writer ctx1 hL1 (Counts.row ht tot) (hrs.row tot) (bivarConstT_writer ctx1 hK1 hL1 hmat)
  have hrslot := encOptVec_get_w (fun _ => encField) (fun _ _ => encField_length _) ctx1.hh hroots
    (fun z => ⟨z.2.val % L z.1, Nat.mod_lt _ (hLpos z)⟩) (Counts.mod hidx hL1)
  have hb := encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun z => encField_zero_eq _) hrslot
  have hev := bivarEvalY_writer ctx1 hK1 hL1 hmat hb
  have hz := (polyLen_writer ctx1 hK1 hev).equal (Counts.constant _ 0)
  have hset := setCoeff_writer ctx1 hD1r (Counts.row hD tot) hpref hb
  have hinner := Writes.branch hz (Writes.encOpt_some (w := fun z => pw z.1) hset) (Writes.encOpt_none hpw1)
  have houter := Writes.branch (Writes.encOpt_isSome hrslot) hinner (Writes.encOpt_none hpw1)
  refine (Writes.branch (Writes.encOpt_isSome hslot) houter (Writes.encOpt_none hpw1)).eq fun z => ?_
  let Rz := RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)
  have haux : ∀ (o : Option (SudanNode (Coefficients (ctx.h z.1)) (D z.1) (K z.1) (L z.1)))
      (rs0 : Fin (t z.1) → Coefficients (ctx.h z.1)) (v : Fin (L z.1)),
      (if (o.map encSudanNode).isSome = true then
        let nd := o.getD (dflt z)
        let r0 := czRoots Rz (ctx.h z.1) rs0 (bivarConstT Rz nd.2) v
        if (r0.map encField).isSome = true then
          let b := r0.getD (fun _ => 0)
          if decide (polyLen Rz (bivarEvalY Rz nd.2 b) = 0) = true then
            encOpt (pw z.1) (some (encFieldVec (setCoeff nd.1 (D z.1) b)))
          else encOpt (pw z.1) none
        else encOpt (pw z.1) none
       else encOpt (pw z.1) none) =
      encOpt (pw z.1) ((match o with
        | none => none
        | some nd =>
          match czRoots Rz (ctx.h z.1) rs0 (bivarConstT Rz nd.2) v with
          | none => none
          | some b =>
            if polyLen Rz (bivarEvalY Rz nd.2 b) = 0 then some (setCoeff nd.1 (D z.1) b) else none).map encFieldVec) := by
    intro o rs0 v; cases o with
    | none => rfl
    | some nd =>
      dsimp only [Option.map_some, Option.isSome_some, Option.getD_some]
      cases czRoots Rz (ctx.h z.1) rs0 (bivarConstT Rz nd.2) v with
      | none => rfl
      | some b =>
        dsimp only [Option.map_some, Option.isSome_some, Option.getD_some, ↓reduceIte]
        by_cases h1 : polyLen Rz (bivarEvalY Rz nd.2 b) = 0
        · simp only [↓reduceIte, h1]; rfl
        · simp only [↓reduceIte, h1]; rfl
  refine (haux (sudanIter (R z.1) (ctx.h z.1) (rs z.1) (init z.1) (D z.1)
      ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩)
    (rs z.1) ⟨z.2.val % L z.1, Nat.mod_lt _ (hLpos z)⟩).trans ?_
  dsimp only [pw, Rz, R, bOps]
  cases h1 : sudanIter (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (ctx.h z.1) (rs z.1) (init z.1) (D z.1)
      ⟨z.2.val / L z.1, (Nat.div_lt_iff_lt_mul (hLpos z)).mpr z.2.isLt⟩ with
  | none => simp
  | some nd =>
    simp only
    cases h2 : czRoots (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (ctx.h z.1) (rs z.1)
        (bivarConstT (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) nd.2)
        ⟨z.2.val % L z.1, Nat.mod_lt _ (hLpos z)⟩ with
    | none => simp
    | some b => simp

end BivarAndSudanWriters

section SudanDecoderWriters

private abbrev sOps (h : Nat) (m : Coefficients h) := RingOps.ofBinary h m

private theorem list_filter_getElem_rank {α : Type} (p : α → Bool) :
    ∀ (l : List α) (c : Nat) (hc : c < (l.filter p).length),
      ∃ i : Nat, ∃ hi : i < l.length,
        p l[i] = true ∧ ((l.take i).filter p).length = c ∧
        (∀ j (hj : j < i), !(p (l[j]'(Nat.lt_trans hj hi)) && decide (((l.take j).filter p).length = c)) = true) ∧
        (l.filter p)[c] = l[i] := by
  intro l; induction l with
  | nil => intro c hc; simp at hc
  | cons x xs ih =>
    intro c hc
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      obtain ⟨i, hi, hpi, hrk, hmin, heq⟩ := ih c hc
      refine ⟨i + 1, Nat.succ_lt_succ hi, hpi, by simpa [hp] using hrk, ?_, heq⟩
      intro j hj; cases j with
      | zero => simp [hp]
      | succ j => simpa [hp] using hmin j (Nat.lt_of_succ_lt_succ hj)
    | true =>
      cases c with
      | zero =>
        refine ⟨0, Nat.zero_lt_succ _, hp, by simp, fun j hj => by omega, ?_⟩
        simp [hp]
      | succ c =>
        simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, Nat.succ_lt_succ_iff] at hc
        obtain ⟨i, hi, hpi, hrk, hmin, heq⟩ := ih c hc
        refine ⟨i + 1, Nat.succ_lt_succ hi, hpi, by simpa [hp] using hrk, ?_, by simpa [hp] using heq⟩
        intro j hj; cases j with
        | zero => simp [hp]
        | succ j =>
          have := hmin j (Nat.lt_of_succ_lt_succ hj)
          simpa [hp] using this

private theorem weightedMonomial_getElem_eq (D W c : Nat) (hc : c < (weightedMonomialList D W).length) :
    let tot := (W + 1) * (W / D + 1)
    let p := isWeightedMonomial D W
    let rank (u : Nat) := (Finset.univ.filter fun v : Fin tot => v.val < u ∧ p v = true).card
    let idx := findFirst fun u : Fin tot => p u && decide (rank u = c)
    (weightedMonomialList D W)[c] = (idx / (W / D + 1), idx % (W / D + 1)) := by
  intro tot p rank idx
  have hlen : (weightedMonomialList D W).length = ((List.finRange tot).filter p).length := by
    simp [weightedMonomialList, tot, p]
  have htake : ∀ u ≤ tot, (((List.finRange tot).take u).filter p).length = rank u := by
    intro u _
    have hmap : ∀ l : List (Fin tot), l.Nodup → (l.filter p).length = (l.toFinset.filter fun v => p v = true).card := by
      intro l hl; rw [← List.toFinset_card_of_nodup (hl.filter p), List.toFinset_filter]
    rw [hmap _ (List.nodup_finRange tot).take]
    congr 1; ext v; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_take_iff_getElem,
      Finset.mem_univ, true_and, List.length_finRange, List.getElem_finRange]
    exact and_congr_left fun _ => ⟨fun ⟨j, hj, hjv⟩ => by rw [← hjv]; exact (Nat.lt_min.mp hj).1,
      fun hv => ⟨v.val, Nat.lt_min.mpr ⟨hv, v.isLt⟩, Fin.ext rfl⟩⟩
  obtain ⟨i, hi, hpi, hrk, hmin, heq⟩ := list_filter_getElem_rank p (List.finRange tot) c (hlen ▸ hc)
  have hit : i < tot := by simpa using hi
  have hidx_eq : idx = i := by
    have hf : ∀ (m : Nat) (q : Fin m → Bool) (k : Nat) (hk : k < m),
        q ⟨k, hk⟩ = true → (∀ j : Fin m, j.val < k → q j = false) → findFirst q = k := by
      intro m; induction m with
      | zero => intro _ _ hk; omega
      | succ m ihm =>
        intro q k hk hqk hqmin
        unfold findFirst; rw [List.finRange_succ, List.find?_cons]
        cases k with
        | zero =>
          change (match q 0 with | true => (some 0 : Option (Fin (m + 1))) | false => _).elim (m + 1) Fin.val = 0
          rw [show q 0 = true from hqk]; rfl
        | succ k =>
          have h0 := hqmin 0 (Nat.zero_lt_succ k)
          simp only [h0, List.find?_map]
          have hsub := ihm (fun j => q j.succ) k (Nat.lt_of_succ_lt_succ hk) hqk
            fun j hj => hqmin j.succ (Nat.succ_lt_succ hj)
          unfold findFirst at hsub
          rw [show (q ∘ Fin.succ) = (fun j : Fin m => q j.succ) from rfl]
          cases hfm : (List.finRange m).find? (fun j => q j.succ) with
          | none => rw [hfm] at hsub; simp at hsub; omega
          | some j => rw [hfm] at hsub; simp at hsub ⊢; exact hsub
    refine hf tot _ i hit ?_ ?_
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [← htake i (le_of_lt hit)]
      exact ⟨by simpa using hpi, hrk⟩
    · intro j hj
      have hm := hmin j.val (by omega)
      rw [← htake j.val (by omega)]
      have hm2 : (p j && decide ((((List.finRange tot).take j.val).filter p).length = c)) = false := by
        cases hpj : p j <;> simp_all
      exact hm2
  simp only [weightedMonomialList, List.getElem_map]
  have hval : ((List.finRange tot).filter p)[c]'(hlen ▸ hc) = (List.finRange tot)[i] := heq
  rw [show ((List.finRange ((W + 1) * (W / D + 1))).filter (isWeightedMonomial D W))[c] =
      (List.finRange tot)[i] from hval, hidx_eq]
  simp

theorem weightedMonomial_len_writer {A : Type} {s : A → List Bool} {D W : A → Nat}
    (hD : Counts s D) (hW : Counts s W) :
    Counts s (fun a => (weightedMonomialList (D a) (W a)).length) := by
  let L (a : A) := W a / D a + 1
  let tot (a : A) := (W a + 1) * L a
  have hL : Counts s L := Counts.add (Counts.div hW hD) (Counts.constant s 1)
  have htot : Counts s tot := Counts.mul (Counts.add hW (Counts.constant s 1)) hL
  have hp : Tests (rowInput s tot) (fun z => isWeightedMonomial (D z.1) (W z.1) z.2) := by
    have hLr := Counts.row hL tot
    have hi := Counts.div (Counts.column s tot) hLr
    have hj := Counts.mod (Counts.column s tot) hLr
    exact Counts.le (Counts.add hi (Counts.mul (Counts.row hD tot) hj)) (Counts.row hW tot)
  refine (Counts.filter htot (fun a v => isWeightedMonomial (D a) (W a) v) hp).same fun a => ?_
  have hl : (weightedMonomialList (D a) (W a)).length =
      ((List.finRange (tot a)).filter (isWeightedMonomial (D a) (W a))).length := by
    simp [weightedMonomialList, tot, L]
  rw [hl, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    ← Finset.card_filter]
  congr 1; ext v; simp

theorem weightedMonomial_get_writer {A : Type} {s : A → List Bool} {D W : A → Nat}
    (hD : Counts s D) (hW : Counts s W)
    (c : ∀ a, Fin (weightedMonomialList (D a) (W a)).length)
    (hc : Counts s (fun a => (c a).val)) :
    Counts s (fun a => ((weightedMonomialList (D a) (W a))[(c a).val]).1) ∧
    Counts s (fun a => ((weightedMonomialList (D a) (W a))[(c a).val]).2) := by
  let L (a : A) := W a / D a + 1
  let tot (a : A) := (W a + 1) * L a
  have hL : Counts s L := Counts.add (Counts.div hW hD) (Counts.constant s 1)
  have htot : Counts s tot := Counts.mul (Counts.add hW (Counts.constant s 1)) hL
  have hp_idx : ∀ {B : Type} {u : B → List Bool} (f : B → A),
      Writes u (fun b => s (f b)) →
      Tests (rowInput u (fun b => tot (f b))) (fun z => isWeightedMonomial (D (f z.1)) (W (f z.1)) z.2) := by
    intro B u f hf
    let rf (b : B) := tot (f b)
    have hLr := Counts.row (Counts.pull hL f hf) rf
    have hi := Counts.div (Counts.column u rf) hLr
    have hj := Counts.mod (Counts.column u rf) hLr
    exact Counts.le (Counts.add hi (Counts.mul (Counts.row (Counts.pull hD f hf) rf) hj))
      (Counts.row (Counts.pull hW f hf) rf)
  let rank (a : A) (u : Nat) :=
    (Finset.univ.filter fun v : Fin (tot a) => v.val < u ∧ isWeightedMonomial (D a) (W a) v = true).card
  have hrank : Counts (rowInput s tot) (fun z => rank z.1 z.2.val) := by
    let rt : Rows tot → Nat := fun z => tot z.1
    have htest : Tests (rowInput (rowInput s tot) rt) (fun w =>
        decide (w.2.val < w.1.2.val) && isWeightedMonomial (D w.1.1) (W w.1.1) w.2) :=
      Tests.and (Counts.lt (Counts.column _ rt) (Counts.row (Counts.column s tot) rt))
        (hp_idx (fun z : Rows tot => z.1) ((Writes.input s).row tot))
    refine (Counts.filter (Counts.row htot tot)
      (fun z v => decide (v.val < z.2.val) && isWeightedMonomial (D z.1) (W z.1) v) htest).same fun z => ?_
    simp [rank]
  let idx (a : A) := findFirst fun u : Fin (tot a) =>
    isWeightedMonomial (D a) (W a) u && decide (rank a u.val = (c a).val)
  have hidx : Counts s idx := Counts.findFirst_w htot _
    (Tests.and (hp_idx id (Writes.input s)) (Counts.equal hrank (Counts.row hc tot)))
  refine ⟨(Counts.div hidx hL).same fun a => ?_, (Counts.mod hidx hL).same fun a => ?_⟩
  · exact congrArg Prod.fst (weightedMonomial_getElem_eq (D a) (W a) (c a).val (c a).isLt).symm
  · exact congrArg Prod.snd (weightedMonomial_getElem_eq (D a) (W a) (c a).val (c a).isLt).symm

theorem unpackBivar_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {D W : A → Nat}
    (hD : Counts s D) (hW : Counts s W)
    {v : ∀ a, Fin (weightedMonomialList (D a) (W a)).length → Coefficients (ctx.h a)}
    (hv : Writes s (fun a => encFieldVec (v a))) :
    Writes s (fun a => encFieldMat (unpackBivar (sOps (ctx.h a) (ctx.modulus a)) (D a) (W a) (v a))) := by
  let K (a : A) := W a + 1
  let L (a : A) := W a / D a + 1
  have hK := Counts.add hW (Counts.constant s 1)
  have hL := Counts.add (Counts.div hW hD) (Counts.constant s 1)
  have hml := weightedMonomial_len_writer hD hW
  refine Writes.encVec_w hK _ ?_
  refine Writes.encVec_w (Counts.row hL K) _ ?_
  let r2 := fun z : Rows K => L z.1
  let ctx2 := (ctx.row K).row r2
  have hml2 := Counts.row (Counts.row hml K) r2
  have hD2 := Counts.row (Counts.row hD K) r2
  have hW2 := Counts.row (Counts.row hW K) r2
  have hi2 := Counts.row (Counts.column s K) r2
  have hk2 := Counts.column (rowInput s K) r2
  have hidx : Counts (rowInput (rowInput s K) r2) (fun w =>
      findFirst fun u : Fin (weightedMonomialList (D w.1.1) (W w.1.1)).length =>
        decide ((weightedMonomialList (D w.1.1) (W w.1.1))[u.val] = (w.1.2.val, w.2.val))) := by
    refine Counts.findFirst_w hml2 _ ?_
    let r3 : Rows r2 → Nat := fun w => (weightedMonomialList (D w.1.1) (W w.1.1)).length
    obtain ⟨hm1, hm2⟩ := weightedMonomial_get_writer (Counts.row hD2 r3) (Counts.row hW2 r3)
      (fun q => q.2) (Counts.column _ r3)
    exact (Tests.and (Counts.equal hm1 (Counts.row hi2 r3)) (Counts.equal hm2 (Counts.row hk2 r3))).same fun q => by
      simp [Prod.ext_iff, Bool.decide_and]
  exact encFieldVec_getD ctx2 hml2 ((hv.row K).row r2) hidx

private abbrev encPair {h : Nat} (p : Coefficients h × Coefficients h) : List Bool :=
  encField p.1 ++ encField p.2

private theorem encPair_length {h : Nat} (p : Coefficients h × Coefficients h) :
    (encPair p).length = 2 * h := by simp [encPair, encField_length]; omega

private theorem encPair_zero_eq (h : Nat) :
    encPair (fun _ : Fin h => (0 : ZMod 2), fun _ : Fin h => (0 : ZMod 2)) = List.replicate (2 * h) false := by
  simp only [encPair, encField_zero_eq, ← List.replicate_add]; congr 1; omega

theorem interpMatrix_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {D W m : A → Nat}
    (hD : Counts s D) (hW : Counts s W) (hm : Counts s m)
    {samples : ∀ a, Fin (m a) → Option (Coefficients (ctx.h a) × Coefficients (ctx.h a))}
    (hsamp : Writes s (fun a => encOptVec (2 * ctx.h a) encPair (samples a))) :
    Writes s (fun a => encFieldMat (interpMatrix (sOps (ctx.h a) (ctx.modulus a)) (D a) (W a) (m a) (samples a))) := by
  have hml := weightedMonomial_len_writer hD hW
  refine Writes.encVec_w hm _ ?_
  refine Writes.encVec_w (Counts.row hml m) _ ?_
  let r2 := fun z : Rows m => (weightedMonomialList (D z.1) (W z.1)).length
  let ctx2 := (ctx.row m).row r2
  have h2h := Counts.mul (Counts.constant _ 2) ctx2.hh
  have hslot := encOptVec_get_w (fun _ => encPair) (fun _ _ => encPair_length _) h2h
    ((hsamp.row m).row r2) (fun w => w.1.2) (Counts.row (Counts.column s m) r2)
  have hpt := encOpt_getD_w (fun _ => encPair) (fun _ => (fun _ => 0, fun _ => 0))
    (fun w => encPair_zero_eq _) hslot
  have hp1 : Writes (rowInput (rowInput s m) r2) (fun w => encField ((samples w.1.1 w.1.2).getD (fun _ => 0, fun _ => 0)).1) :=
    (hpt.take ctx2.hh).eq fun _ => List.take_left' (encField_length _)
  have hp2 : Writes (rowInput (rowInput s m) r2) (fun w => encField ((samples w.1.1 w.1.2).getD (fun _ => 0, fun _ => 0)).2) :=
    (hpt.drop ctx2.hh).eq fun _ => List.drop_left' (encField_length _)
  obtain ⟨hm1, hm2⟩ := weightedMonomial_get_writer (Counts.row (Counts.row hD m) r2)
    (Counts.row (Counts.row hW m) r2) (fun w => w.2) (Counts.column (rowInput s m) r2)
  have hprod := fast_multiply_writer ctx2 (ringPow_writer ctx2 hp1 hm1) (ringPow_writer ctx2 hp2 hm2)
  refine (Writes.branch (Writes.encOpt_isSome hslot) hprod (fast_zero_writer ctx2)).eq fun w => ?_
  unfold interpMatrix; cases samples w.1.1 w.1.2 <;> rfl

theorem sudanDecode_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {D W m t : A → Nat}
    (hD : Counts s D) (hW : Counts s W) (hm : Counts s m) (ht : Counts s t)
    {rs : ∀ a, Fin (t a) → Coefficients (ctx.h a)}
    {samples : ∀ a, Fin (m a) → Option (Coefficients (ctx.h a) × Coefficients (ctx.h a))}
    (hrs : Writes s (fun a => encFieldVec (rs a)))
    (hsamp : Writes s (fun a => encOptVec (2 * ctx.h a) encPair (samples a))) :
    Writes s (fun a => encOptVec ((D a + 1) * ctx.h a) encFieldVec
      (sudanDecode (sOps (ctx.h a) (ctx.modulus a)) (D a) (W a) (m a) (t a) (ctx.h a) (rs a) (samples a))) := by
  have hM := interpMatrix_writer ctx hD hW hm hsamp
  have hker := gaussKernel_writer ctx hm (weightedMonomial_len_writer hD hW) hM
  have hP := unpackBivar_writer ctx hD hW hker
  have hWD := Counts.div hW hD
  exact sudanExtract_writer ctx hD (Counts.add hW (Counts.constant s 1))
    (Counts.add hWD (Counts.constant s 1)) hWD ht hrs hP

theorem filterUniqueRoot_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {D cap : A → Nat}
    (hD : Counts s D) (hcap : Counts s cap)
    {cands : ∀ a, Fin (cap a) → Option (Fin (D a + 1) → Coefficients (ctx.h a))}
    {t₀ z : ∀ a, Coefficients (ctx.h a)}
    (hcands : Writes s (fun a => encOptVec ((D a + 1) * ctx.h a) encFieldVec (cands a)))
    (ht₀ : Writes s (fun a => encField (t₀ a)))
    (hz : Writes s (fun a => encField (z a))) :
    Writes s (fun a => encOpt (ctx.h a)
      ((filterUniqueRoot (sOps (ctx.h a) (ctx.modulus a)) (cands a) (t₀ a) (z a)).map encField)) := by
  let R (a : A) := sOps (ctx.h a) (ctx.modulus a)
  let hD1 := Counts.add hD (Counts.constant s 1)
  have hpw := Counts.mul hD1 ctx.hh
  let matches_ (a : A) : Fin (cap a) → Option (Fin (D a + 1) → Coefficients (ctx.h a)) := fun i =>
    match cands a i with
    | none => none
    | some p => if (R a).eq (polyEval (R a) p (t₀ a)) (z a) then some p else none
  have hmat : Writes s (fun a => encOptVec ((D a + 1) * ctx.h a) encFieldVec (matches_ a)) := by
    refine Writes.encVec_w hcap _ ?_
    let ctx1 := ctx.row cap
    have hpw1 := Counts.row hpw cap
    have hslot := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) hpw1
      (hcands.row cap) (fun w => w.2) (Counts.column s cap)
    have hp := encOpt_getD_w (fun _ => encFieldVec) (fun _ _ _ => 0) (fun _ => encFieldVec_zero_eq _ _) hslot
    have heq := (polyEval_writer ctx1 (Counts.row hD1 cap) hp (ht₀.row cap)).equalWord (hz.row cap)
    refine (Writes.branch (Tests.and (Writes.encOpt_isSome hslot) heq) hslot (Writes.encOpt_none hpw1)).eq fun w => ?_
    exact (encOpt_filter_eq ((D w.1 + 1) * ctx.h w.1) encFieldVec (fun _ _ => 0) (cands w.1 w.2)
      (fun p => decide (encField (polyEval (R w.1) p (t₀ w.1)) = encField (z w.1)))).trans (by
      unfold matches_
      cases cands w.1 w.2 with
      | none => rfl
      | some p => rfl)
  let uniq (a : A) : Fin (cap a) → Option (Fin (D a + 1) → Coefficients (ctx.h a)) := fun i =>
    match matches_ a i with
    | none => none
    | some p =>
      let dup := findFirst fun j : Fin (cap a) =>
        if j.val < i.val then
          match matches_ a j with
          | none => false
          | some q => (List.finRange (D a + 1)).all fun d => (R a).eq (p d) (q d)
        else false
      if dup = cap a then some p else none
  have huniq : Writes s (fun a => encOptVec ((D a + 1) * ctx.h a) encFieldVec (uniq a)) := by
    refine Writes.encVec_w hcap _ ?_
    have hpw1 := Counts.row hpw cap
    have hcap1 := Counts.row hcap cap
    have hi1 := Counts.column s cap
    have hsi := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) hpw1
      (hmat.row cap) (fun w => w.2) hi1
    have hdup : Counts (rowInput s cap) (fun w =>
        findFirst fun j : Fin (cap w.1) =>
          if j.val < w.2.val then
            match matches_ w.1 j with
            | none => false
            | some q => (List.finRange (D w.1 + 1)).all fun d =>
                (R w.1).eq (((matches_ w.1 w.2).getD (fun _ _ => 0)) d) (q d)
          else false) := by
      refine Counts.findFirst_w hcap1 _ ?_
      let r2 : Rows cap → Nat := fun w => cap w.1
      have hsi2 := hsi.row r2
      have hsj2 := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) (Counts.row hpw1 r2)
        ((hmat.row cap).row r2) (fun q => q.2) (Counts.column (rowInput s cap) r2)
      have hpi := encOpt_getD_w (fun _ => encFieldVec) (fun _ _ _ => 0) (fun _ => encFieldVec_zero_eq _ _) hsi2
      have hqj := encOpt_getD_w (fun _ => encFieldVec) (fun _ _ _ => 0) (fun _ => encFieldVec_zero_eq _ _) hsj2
      have ht := Tests.and (Counts.lt (Counts.column _ r2) (Counts.row hi1 r2))
        (Tests.and (Writes.encOpt_isSome hsj2) (encFieldVec_eq_test hpi hqj))
      refine ht.same fun q => ?_
      have haux : ∀ (a b : Nat) (o : Option (Fin (D q.1.1 + 1) → Coefficients (ctx.h q.1.1)))
          (p : Fin (D q.1.1 + 1) → Coefficients (ctx.h q.1.1)),
          (decide (a < b) && ((o.map encFieldVec).isSome &&
            (List.finRange (D q.1.1 + 1)).all fun d => decide (coeffs (p d) = coeffs ((o.getD (fun _ _ => 0)) d)))) =
          if a < b then match o with
            | none => false
            | some r => (List.finRange (D q.1.1 + 1)).all fun d => decide (coeffs (p d) = coeffs (r d))
          else false := by
        intro a b o p; by_cases hlt : a < b
        · rw [decide_eq_true hlt, Bool.true_and, ite_eq_left hlt]; cases o <;> rfl
        · rw [decide_eq_false hlt, Bool.false_and, ite_eq_right hlt]
      refine (haux q.2.val q.1.2.val (matches_ q.1.1 q.2) ((matches_ q.1.1 q.1.2).getD (fun _ _ => 0))).trans ?_
      split_ifs <;> first | rfl | (cases h : matches_ q.1.1 q.2 <;> simp [R, sOps, RingOps.ofBinary])
    refine (Writes.branch (Tests.and (Writes.encOpt_isSome hsi) (Counts.equal hdup hcap1))
      hsi (Writes.encOpt_none hpw1)).eq fun w => ?_
    refine (encOpt_filter_eq ((D w.1 + 1) * ctx.h w.1) encFieldVec (fun _ _ => 0) (matches_ w.1 w.2)
      (fun p => decide ((findFirst fun j : Fin (cap w.1) =>
        if j.val < w.2.val then match matches_ w.1 j with
          | none => false
          | some r => (List.finRange (D w.1 + 1)).all fun d => (R w.1).eq (p d) (r d)
        else false) = cap w.1))).trans ?_
    dsimp only [uniq]
    cases hm : matches_ w.1 w.2 with
    | none => rfl
    | some p =>
      refine congrArg (encOpt ((D w.1 + 1) * ctx.h w.1)) (congrArg (Option.map encFieldVec) ?_)
      have hite : ∀ (a b : Nat) (x y : Option (Fin (D w.1 + 1) → Coefficients (ctx.h w.1))),
          a = b → (if decide (a = cap w.1) = true then x else y) = (if b = cap w.1 then x else y) := by
        rintro a _ x y rfl; by_cases h : a = cap w.1 <;> simp [h]
      refine hite _ _ _ _ (congrArg findFirst (funext fun j => ?_))
      split_ifs <;> first | rfl | (cases matches_ w.1 j <;> rfl)
  have hcomp := Writes.compactOpt_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _)
    hcap (Counts.constant s 2) hpw huniq
  have hc0 := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) hpw hcomp
    (fun _ => ⟨0, by omega⟩) (Counts.constant s 0)
  have hc1 := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) hpw hcomp
    (fun _ => ⟨1, by omega⟩) (Counts.constant s 1)
  have hp0 := encOpt_getD_w (fun _ => encFieldVec) (fun _ _ _ => 0) (fun _ => encFieldVec_zero_eq _ _) hc0
  have hconst := encFieldVec_get ctx hp0 (fun a => ⟨0, Nat.succ_pos (D a)⟩) (Counts.constant s 0)
  refine (Writes.branch (Tests.and (Writes.encOpt_isSome hc0) (Writes.encOpt_isSome hc1).not)
    (Writes.encOpt_some (w := ctx.h) hconst) (Writes.encOpt_none ctx.hh)).eq fun a => ?_
  refine (encOpt_pair_unique_eq (ctx.h a) encFieldVec encField (fun _ _ => 0)
    (compactOpt 2 (uniq a) ⟨0, by omega⟩) (compactOpt 2 (uniq a) ⟨1, by omega⟩)
    (fun p => p ⟨0, Nat.succ_pos (D a)⟩)).trans (congrArg (encOpt (ctx.h a)) (congrArg (Option.map encField) ?_))
  unfold filterUniqueRoot; dsimp only
  have h01 : ∀ {u2 : Fin (cap a) → Option (Fin (D a + 1) → Coefficients (ctx.h a))} (k : Fin 2),
      (∀ i, uniq a i = u2 i) → compactOpt 2 (uniq a) k = compactOpt 2 u2 k :=
    fun k hu => congrFun (congrArg (compactOpt 2) (funext hu)) k
  split
  · rename_i p h0 h1
    have hp0 : compactOpt 2 (uniq a) ⟨0, by omega⟩ = some p := by
      rw [← h0]; refine h01 _ fun i => ?_
      dsimp only [uniq, matches_, R]; cases cands a i with
      | none => rfl
      | some q =>
        dsimp only; split_ifs with he
        · dsimp only
          have hf : ∀ m n : Nat, m = n → (if m = cap a then some q else none) = (if n = cap a then some q else none) := by
            rintro _ _ rfl; rfl
          refine hf _ _ (congrArg findFirst (funext fun j => ?_))
          by_cases hlt : j.val < i.val
          · simp only [hlt, ↓reduceIte]; cases cands a j with
            | none => rfl
            | some r => dsimp only; split_ifs <;> rfl
          · simp only [hlt, ↓reduceIte]
        · rfl
    have hp1 : compactOpt 2 (uniq a) ⟨1, by omega⟩ = none := by
      rw [← h1]; refine h01 _ fun i => ?_
      dsimp only [uniq, matches_, R]; cases cands a i with
      | none => rfl
      | some q =>
        dsimp only; split_ifs with he
        · dsimp only
          have hf : ∀ m n : Nat, m = n → (if m = cap a then some q else none) = (if n = cap a then some q else none) := by
            rintro _ _ rfl; rfl
          refine hf _ _ (congrArg findFirst (funext fun j => ?_))
          by_cases hlt : j.val < i.val
          · simp only [hlt, ↓reduceIte]; cases cands a j with
            | none => rfl
            | some r => dsimp only; split_ifs <;> rfl
          · simp only [hlt, ↓reduceIte]
        · rfl
    rw [hp0, hp1]
  · rename_i x y hne
    cases hu0 : compactOpt 2 (uniq a) ⟨0, by omega⟩ with
    | none => rfl
    | some p =>
      cases hu1 : compactOpt 2 (uniq a) ⟨1, by omega⟩ with
      | some _ => rfl
      | none =>
        exfalso
        have h0' : compactOpt 2 (uniq a) ⟨0, by omega⟩ = some p := hu0
        have h1' : compactOpt 2 (uniq a) ⟨1, by omega⟩ = none := hu1
        refine hne p ?_ ?_
        · rw [← h0']; symm; refine h01 _ fun i => ?_
          dsimp only [uniq, matches_, R]; cases cands a i with
          | none => rfl
          | some q =>
            dsimp only; split_ifs
            · dsimp only
              have hf : ∀ m n : Nat, m = n → (if m = cap a then some q else none) = (if n = cap a then some q else none) := by
                rintro _ _ rfl; rfl
              refine hf _ _ (congrArg findFirst (funext fun j => ?_))
              by_cases hlt : j.val < i.val
              · simp only [hlt, ↓reduceIte]; cases cands a j with
                | none => rfl
                | some r => dsimp only; split_ifs <;> rfl
              · simp only [hlt, ↓reduceIte]
            · rfl
        · refine (h01 _ fun i => ?_).symm.trans h1'
          dsimp only [uniq, matches_, R]; cases cands a i with
          | none => rfl
          | some q =>
            dsimp only; split_ifs
            · dsimp only
              have hf : ∀ m n : Nat, m = n → (if m = cap a then some q else none) = (if n = cap a then some q else none) := by
                rintro _ _ rfl; rfl
              refine hf _ _ (congrArg findFirst (funext fun j => ?_))
              by_cases hlt : j.val < i.val
              · simp only [hlt, ↓reduceIte]; cases cands a j with
                | none => rfl
                | some r => dsimp only; split_ifs <;> rfl
              · simp only [hlt, ↓reduceIte]
            · rfl

theorem binAbscissas_writer {A : Type} {s : A → List Bool} {h J : A → Nat}
    (hh : Counts s h) (hJ : Counts s J) :
    Writes s (fun a => encFieldVec (binAbscissas (h a) (J a))) :=
  Writes.encVec_w hJ _ (lowEntry_writer (Counts.row hh J) (Counts.add (Counts.column s J) (Counts.constant _ 1)))

theorem quadCurve_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {dim : A → Nat}
    (hdim : Counts s dim) {x u v : ∀ a, Fin (dim a) → Coefficients (ctx.h a)}
    {t : ∀ a, Coefficients (ctx.h a)}
    (hx : Writes s (fun a => encFieldVec (x a)))
    (hu : Writes s (fun a => encFieldVec (u a)))
    (hv : Writes s (fun a => encFieldVec (v a)))
    (ht : Writes s (fun a => encField (t a))) :
    Writes s (fun a => encFieldVec (quadCurve (sOps (ctx.h a) (ctx.modulus a)) (x a) (u a) (v a) (t a))) := by
  refine Writes.encVec_w hdim _ ?_
  let ctx1 := ctx.row dim
  have hi := Counts.column s dim
  have ht1 := ht.row dim
  exact fast_add_writer ctx1 (encFieldVec_get ctx1 (hx.row dim) (fun z => z.2) hi)
    (fast_add_writer ctx1 (fast_multiply_writer ctx1 ht1 (encFieldVec_get ctx1 (hu.row dim) (fun z => z.2) hi))
      (fast_multiply_writer ctx1 (fast_multiply_writer ctx1 ht1 ht1)
        (encFieldVec_get ctx1 (hv.row dim) (fun z => z.2) hi)))

theorem pinnedCurveWithZero_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {dim : A → Nat}
    (hdim : Counts s dim) {x a v : ∀ u, Fin (dim u) → Coefficients (ctx.h u)}
    {t₀ t : ∀ u, Coefficients (ctx.h u)}
    (hx : Writes s (fun u => encFieldVec (x u)))
    (ha : Writes s (fun u => encFieldVec (a u)))
    (hv : Writes s (fun u => encFieldVec (v u)))
    (ht₀ : Writes s (fun u => encField (t₀ u)))
    (ht : Writes s (fun u => encField (t u))) :
    Writes s (fun u => encFieldVec (pinnedCurveWithZero (sOps (ctx.h u) (ctx.modulus u)) (x u) (a u) (v u) (t₀ u) (t u))) := by
  have hu : Writes s (fun u => encFieldVec fun i : Fin (dim u) =>
      let R := sOps (ctx.h u) (ctx.modulus u)
      R.mul (R.sub (R.sub (a u i) (x u i)) (R.mul (R.mul (t₀ u) (t₀ u)) (v u i))) (R.inv (t₀ u))) := by
    refine Writes.encVec_w hdim _ ?_
    let ctx1 := ctx.row dim
    have hi := Counts.column s dim
    have ht1 := ht₀.row dim
    exact fast_multiply_writer ctx1
      (fast_add_writer ctx1
        (fast_add_writer ctx1 (encFieldVec_get ctx1 (ha.row dim) (fun z => z.2) hi)
          (encFieldVec_get ctx1 (hx.row dim) (fun z => z.2) hi))
        (fast_multiply_writer ctx1 (fast_multiply_writer ctx1 ht1 ht1)
          (encFieldVec_get ctx1 (hv.row dim) (fun z => z.2) hi)))
      (fast_inverse_writer ctx1 ht1)
  have hpc := quadCurve_writer ctx hdim hx hu hv ht
  refine (Writes.branch (ht₀.equalWord (fast_zero_writer ctx)) ha hpc).eq fun u => ?_
  unfold pinnedCurveWithZero pinnedCurve; dsimp only [sOps, RingOps.ofBinary]
  split_ifs <;> first | rfl | (simp_all [encField])

theorem curveSamples_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {J B : A → Nat}
    (hJ : Counts s J) (hB : Counts s B)
    {pts : ∀ a, Fin (J a) → Coefficients (ctx.h a)}
    {lists : ∀ a, Fin (J a) → Fin (B a) → Option (Coefficients (ctx.h a))}
    (hpts : Writes s (fun a => encFieldVec (pts a)))
    (hlists : Writes s (fun a => encOptFieldMat (lists a))) :
    Writes s (fun a => encOptVec (2 * ctx.h a) encPair (curveSamples (pts a) (lists a))) := by
  let tot (a : A) := J a * B a
  have htot := Counts.mul hJ hB
  refine Writes.encVec_w htot _ ?_
  let ctx1 := ctx.row tot
  have hB1 := Counts.row hB tot
  have hidx := Counts.column s tot
  have hBpos : ∀ z : Rows tot, 0 < B z.1 := fun z => Nat.pos_of_ne_zero fun hz => by
    have := z.2.isLt; simp [tot, hz] at this
  have hj := Counts.div hidx hB1
  have hb := Counts.mod hidx hB1
  have hpt := encFieldVec_get ctx1 (hpts.row tot)
    (fun z => ⟨z.2.val / B z.1, (Nat.div_lt_iff_lt_mul (hBpos z)).mpr z.2.isLt⟩) hj
  have hrowW := Counts.mul hB1 (Counts.add ctx1.hh (Counts.constant _ 1))
  have hrow : Writes (rowInput s tot) (fun z => encOptVec (ctx.h z.1) encField
      (lists z.1 ⟨z.2.val / B z.1, (Nat.div_lt_iff_lt_mul (hBpos z)).mpr z.2.isLt⟩)) :=
    Writes.encVec_get (n := fun z => J z.1) (w := fun z => B z.1 * (ctx.h z.1 + 1))
      (f := fun z j => encOptVec (ctx.h z.1) encField (lists z.1 j)) hrowW
      (fun z j => encOptVec_length (ctx.h z.1) encField (fun _ => encField_length _) (lists z.1 j))
      ((hlists.row tot).eq fun _ => rfl)
      (fun z => ⟨z.2.val / B z.1, (Nat.div_lt_iff_lt_mul (hBpos z)).mpr z.2.isLt⟩) hj
  have hslot := encOptVec_get_w (fun _ => encField) (fun _ _ => encField_length _) ctx1.hh hrow
    (fun z => ⟨z.2.val % B z.1, Nat.mod_lt _ (hBpos z)⟩) hb
  have hy := encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun _ => encField_zero_eq _) hslot
  refine (Writes.branch (Writes.encOpt_isSome hslot)
    (Writes.encOpt_some (w := fun z => 2 * ctx.h z.1) (hpt.append hy))
    (Writes.encOpt_none (Counts.mul (Counts.constant _ 2) ctx1.hh))).eq fun z => ?_
  unfold curveSamples; rw [dite_eq_left (hBpos z)]; dsimp only [ctx1, BinaryCtx.row]
  cases lists z.1 ⟨z.2.val / B z.1, (Nat.div_lt_iff_lt_mul (hBpos z)).mpr z.2.isLt⟩
    ⟨z.2.val % B z.1, Nat.mod_lt _ (hBpos z)⟩ <;>
    simp only [Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, Option.getD_some]

theorem curveDecodeValues_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {J B D W t : A → Nat}
    (hJ : Counts s J) (hB : Counts s B) (hD : Counts s D) (hW : Counts s W) (ht : Counts s t)
    {pts : ∀ a, Fin (J a) → Coefficients (ctx.h a)}
    {lists : ∀ a, Fin (J a) → Fin (B a) → Option (Coefficients (ctx.h a))}
    {rs : ∀ a, Fin (t a) → Coefficients (ctx.h a)}
    (hpts : Writes s (fun a => encFieldVec (pts a)))
    (hlists : Writes s (fun a => encOptFieldMat (lists a)))
    (hrs : Writes s (fun a => encFieldVec (rs a))) :
    Writes s (fun a => encOptVec (ctx.h a) encField
      (curveDecodeValues (sOps (ctx.h a) (ctx.modulus a)) (D := D a) (W := W a) (ctx.h a) (pts a) (lists a) (rs a))) := by
  have hdec := sudanDecode_writer ctx hD hW (Counts.mul hJ hB) ht hrs (curveSamples_writer ctx hJ hB hpts hlists)
  have hWD := Counts.div hW hD
  have hpw := Counts.mul (Counts.add hD (Counts.constant s 1)) ctx.hh
  refine Writes.encVec_w hWD _ ?_
  let rWD (a : A) := W a / D a
  let ctx1 := ctx.row rWD
  have hslot := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) (Counts.row hpw rWD)
    (hdec.row rWD) (fun z => z.2) (Counts.column s rWD)
  have hp := encOpt_getD_w (fun _ => encFieldVec) (fun _ _ _ => 0) (fun _ => encFieldVec_zero_eq _ _) hslot
  have hc0 := encFieldVec_get ctx1 hp (fun z => ⟨0, Nat.succ_pos (D z.1)⟩) (Counts.constant _ 0)
  refine (Writes.branch (Writes.encOpt_isSome hslot)
    (Writes.encOpt_some (w := fun z => ctx.h z.1) hc0) (Writes.encOpt_none ctx1.hh)).eq fun z => ?_
  unfold curveDecodeValues; cases sudanDecode _ _ _ _ _ _ _ _ z.2 <;> rfl

theorem localDecoder_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {J B D W t : A → Nat}
    (hJ : Counts s J) (hB : Counts s B) (hD : Counts s D) (hW : Counts s W) (ht : Counts s t)
    {pts : ∀ a, Fin (J a) → Coefficients (ctx.h a)}
    {lists : ∀ a, Fin (J a) → Fin (B a) → Option (Coefficients (ctx.h a))}
    {rs : ∀ a, Fin (t a) → Coefficients (ctx.h a)}
    {t₀ z : ∀ a, Coefficients (ctx.h a)}
    (hpts : Writes s (fun a => encFieldVec (pts a)))
    (hlists : Writes s (fun a => encOptFieldMat (lists a)))
    (hrs : Writes s (fun a => encFieldVec (rs a)))
    (ht₀ : Writes s (fun a => encField (t₀ a)))
    (hz : Writes s (fun a => encField (z a))) :
    Writes s (fun a => encOpt (ctx.h a)
      ((localDecoder (sOps (ctx.h a) (ctx.modulus a)) (D := D a) (W := W a) (ctx.h a)
        (pts a) (lists a) (rs a) (t₀ a) (z a)).map encField)) := by
  have hdec := sudanDecode_writer ctx hD hW (Counts.mul hJ hB) ht hrs (curveSamples_writer ctx hJ hB hpts hlists)
  have hfilt := filterUniqueRoot_writer ctx hD (Counts.div hW hD) hdec ht₀ hz
  refine (Writes.branch (ht₀.equalWord (fast_zero_writer ctx)) (Writes.encOpt_none ctx.hh) hfilt).eq fun a => ?_
  unfold localDecoder; dsimp only [sOps, RingOps.ofBinary, encField]
  split_ifs <;> first | rfl | (simp_all)

theorem majorityOpt_field_writer {A : Type} {s : A → List Bool} {h n : A → Nat}
    (hh : Counts s h) (hn : Counts s n)
    {xs : ∀ a, Fin (n a) → Option (Coefficients (h a))}
    (hxs : Writes s (fun a => encOptVec (h a) encField (xs a))) :
    Writes s (fun a => encOpt (h a)
      ((majorityOpt (fun x y => decide (coeffs x = coeffs y)) (xs a)).map encField)) := by
  let majPred (a : A) (i : Fin (n a)) : Bool :=
    match xs a i with
    | none => false
    | some v =>
      decide (n a < 2 * (List.ofFn fun j : Fin (n a) =>
        match xs a j with | none => false | some u => decide (coeffs u = coeffs v)).count true)
  have hpred : Tests (rowInput s n) (fun z => majPred z.1 z.2) := by
    have hsi := encOptVec_get_w (fun _ => encField) (fun _ _ => encField_length _) (Counts.row hh n)
      (hxs.row n) (fun z => z.2) (Counts.column s n)
    have hcnt : Counts (rowInput s n) (fun z => (List.ofFn fun j : Fin (n z.1) =>
        match xs z.1 j with
        | none => false
        | some u => decide (coeffs u = coeffs ((xs z.1 z.2).getD (fun _ => 0)))).count true) := by
      let r2 : Rows n → Nat := fun z => n z.1
      have hsj := encOptVec_get_w (fun _ => encField) (fun _ _ => encField_length _) (Counts.row (Counts.row hh n) r2)
        ((hxs.row n).row r2) (fun w => w.2) (Counts.column (rowInput s n) r2)
      have hvi := encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun _ => encField_zero_eq _) (hsi.row r2)
      have huj := encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun _ => encField_zero_eq _) hsj
      have hsjTest : Tests (rowInput (rowInput s n) r2) (fun w => (xs w.1.1 w.2).isSome) :=
        (Writes.encOpt_isSome hsj).same fun w => by simp
      refine (Counts.filter (Counts.row hn n) (fun z j => (xs z.1 j).isSome &&
        decide (encField ((xs z.1 j).getD (fun _ => 0)) = encField ((xs z.1 z.2).getD (fun _ => 0))))
        (Tests.and hsjTest (huj.equalWord hvi))).same fun z => ?_
      rw [← Finset.card_filter, List.count_eq_countP, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter]
      congr 1; ext j
      cases hxj : xs z.1 j <;> simp [hxj, Bool.and_eq_true, Function.comp, encField]
    refine (Tests.and (Writes.encOpt_isSome hsi) (Counts.lt (Counts.row hn n) (Counts.mul (Counts.constant _ 2) hcnt))).same fun z => ?_
    dsimp only [majPred]
    cases h : xs z.1 z.2 with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.isSome_some, Bool.true_and, Option.getD_some]
      refine congrArg (fun k => decide (n z.1 < 2 * k)) (congrArg (List.count true) (congrArg List.ofFn (funext fun j => by
        cases xs z.1 j <;> rfl)))
  have hidx := Counts.findFirst_w hn majPred hpred
  have hdite_eq : ∀ {β : Type} {m : Nat} {ys : Fin m → Option β} {p q : Nat}, p = q →
      (if hi : p < m then ys ⟨p, hi⟩ else none) = (if hi : q < m then ys ⟨q, hi⟩ else none) := by
    rintro _ _ _ _ _ rfl; rfl
  refine Writes.decideCases (Counts.lt hidx hn) ?_ ?_
  · refine (encOptVec_get_w (fun _ => encField) (fun _ _ => encField_length _)
      (Writes.reindex hh Subtype.val) (Writes.reindex hxs Subtype.val)
      (fun z => ⟨findFirst (majPred z.1), z.2⟩) (Writes.reindex hidx Subtype.val)).eq fun z => ?_
    have hz : findFirst (majPred z.1) < n z.1 := z.2
    refine congrArg (encOpt (h z.1)) (congrArg (Option.map encField) ?_)
    symm; unfold majorityOpt; dsimp only
    refine (hdite_eq (q := findFirst (majPred z.1)) (congrArg findFirst (funext fun i => ?_))).trans (dite_eq_left hz)
    dsimp only [majPred]; cases hxi : xs z.1 i <;> simp only
    refine congrArg (fun k => decide (n z.1 < 2 * k)) (congrArg (List.count true) (congrArg List.ofFn (funext fun j => ?_)))
    cases hxj : xs z.1 j <;> simp only
  · refine (Writes.encOpt_none (Writes.reindex hh Subtype.val)).eq fun z => ?_
    have hz : ¬ findFirst (majPred z.1) < n z.1 := z.2
    refine congrArg (encOpt (h z.1)) ?_
    symm; unfold majorityOpt; dsimp only
    rw [(hdite_eq (q := findFirst (majPred z.1)) (congrArg findFirst (funext fun i => ?_))).trans (dite_eq_right hz)]
    rfl
    dsimp only [majPred]; cases hxi : xs z.1 i <;> simp only
    refine congrArg (fun k => decide (n z.1 < 2 * k)) (congrArg (List.count true) (congrArg List.ofFn (funext fun j => ?_)))
    cases hxj : xs z.1 j <;> simp only

theorem transcriptToFieldVec_eq {s h : Nat} (t : Transcript (s * h)) :
    encFieldVec (transcriptToFieldVec s h t) = List.ofFn t := by
  refine List.ext_getElem (by simp [encFieldVec_length]) fun idx hi _ => ?_
  have hlt : idx < s * h := by simpa [encFieldVec_length] using hi
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by simp [hz] at hlt
  let i : Fin s := ⟨idx / h, (Nat.div_lt_iff_lt_mul hh).mpr hlt⟩
  let j : Fin h := ⟨idx % h, Nat.mod_lt _ hh⟩
  have hslice := encVec_get_slice h (fun r : Fin s => encField (transcriptToFieldVec s h t r))
    (fun _ => encField_length _) i
  have hj_lt : j.val < ((encFieldVec (transcriptToFieldVec s h t)).drop (i.val * h) |>.take h).length := by
    rw [show ((encFieldVec (transcriptToFieldVec s h t)).drop (i.val * h)).take h =
      encField (transcriptToFieldVec s h t i) from hslice, encField_length]; exact j.isLt
  have h1 := congrArg (fun l : List Bool => l[j.val]?) hslice
  rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop,
    show i.val * h + j.val = idx from by dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx h] at h1
  have hget : (encFieldVec (transcriptToFieldVec s h t))[idx]? =
      some ((encField (transcriptToFieldVec s h t i))[j.val]'(by rw [encField_length]; exact j.isLt)) := by
    rw [show encVec (fun r : Fin s => encField (transcriptToFieldVec s h t r)) = encFieldVec (transcriptToFieldVec s h t) from rfl] at h1
    rw [h1, List.getElem?_eq_getElem (by rw [encField_length]; exact j.isLt)]
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget
  rw [hget, List.getElem_ofFn]
  simp only [encField, coeffs, transcriptToFieldVec, transcriptToCoeff, List.getElem_ofFn]
  have hinv := congrFun ((vectorCode h).apply_symm_apply (AdaptiveSATBlocks.readTable t i)) ⟨j.val, j.isLt⟩
  rw [hinv]
  exact congrArg t (Fin.ext (by simp [finProdFinEquiv, i, j]; exact Nat.mod_add_div idx h))

theorem transcriptToOptFieldVec_writer {A : Type} {s : A → List Bool} {B h : A → Nat}
    (hB : Counts s B) (hh : Counts s h)
    {t : ∀ a, Transcript (B a * (h a + 1))}
    (ht : Writes s (fun a => List.ofFn (t a))) :
    Writes s (fun a => encOptVec (h a) encField (transcriptToOptFieldVec (B a) (h a) (t a))) := by
  refine Writes.encVec_w hB _ ?_
  have hh1 := Counts.row (Counts.add hh (Counts.constant s 1)) B
  have hrow := ((ht.row B).drop (Counts.mul (Counts.column s B) hh1)).take hh1
  have hflag := hrow.head
  have hbody := hrow.drop (Counts.constant _ 1)
  refine (Writes.branch hflag (Writes.encOpt_some (w := fun z => h z.1) hbody)
    (Writes.encOpt_none (Counts.row hh B))).eq fun z => ?_
  have hrow_eq : ((List.ofFn (t z.1)).drop (z.2.val * (h z.1 + 1))).take (h z.1 + 1) =
      List.ofFn (AdaptiveSATBlocks.readTable (t z.1) z.2) := by
    have hmul_le : z.2.val * (h z.1 + 1) + (h z.1 + 1) ≤ B z.1 * (h z.1 + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ z.2.isLt
    refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega) fun i hi _ => ?_
    have hlt : i < h z.1 + 1 := by simp only [List.length_take, List.length_drop, List.length_ofFn] at hi; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, AdaptiveSATBlocks.readTable]
    exact congrArg (t z.1) (Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]))
  change (if ((((List.ofFn (t z.1)).drop (z.2.val * (h z.1 + 1))).take (h z.1 + 1)).headD false) = true then _ else _) = _
  rw [hrow_eq]
  unfold transcriptToOptFieldVec AdaptiveSATBlocks.readPair
  dsimp only
  have h0_eq : (AdaptiveSATBlocks.readTable (t z.1) z.2) 0 =
      (AdaptiveSATBlocks.readTable (t z.1) z.2) ⟨0, Nat.zero_lt_succ (h z.1)⟩ := rfl
  have hcast0 : (⟨(Fin.castAdd (h z.1) ⟨0, Nat.zero_lt_one⟩).val,
      by simp⟩ : Fin (h z.1 + 1)) = ⟨0, Nat.zero_lt_succ (h z.1)⟩ := rfl
  cases hf : AdaptiveSATBlocks.readTable (t z.1) z.2 ⟨0, Nat.zero_lt_succ (h z.1)⟩ with
  | false =>
    rw [List.ofFn_succ, List.headD_cons, h0_eq]
    simp only [hcast0, hf, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | true =>
    rw [List.ofFn_succ, List.headD_cons, List.drop_succ_cons, List.drop_zero, h0_eq]
    simp only [hcast0, hf, ↓reduceIte, Option.map_some, encOpt, List.cons.injEq, true_and,
      encField, coeffs, transcriptToCoeff]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn]
    have hinv := congrFun ((vectorCode (h z.1)).apply_symm_apply
      (fun j : Fin (h z.1) => AdaptiveSATBlocks.readTable (t z.1) z.2 ⟨(Fin.natAdd 1 j).val, by have := j.isLt; simp; omega⟩))
      ⟨i, by simpa using hi⟩
    rw [hinv]
    exact congrArg (AdaptiveSATBlocks.readTable (t z.1) z.2) (Fin.ext (by simp [Nat.add_comm]))

end SudanDecoderWriters

end NPOracle.WeakList
