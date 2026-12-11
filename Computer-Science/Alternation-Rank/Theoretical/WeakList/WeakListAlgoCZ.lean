import Theoretical.WeakList.WeakListAlgoPoly

namespace NPOracle.WeakList

open BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
open SATQueryCertificate ThresholdEncoding TodaExistential.Timed

section OptionHelpers

theorem encField_zero_eq (h : Nat) :
    encField (fun _ : Fin h => (0 : ZMod 2)) = List.replicate h false :=
  List.ext_getElem (by simp [encField, coeffs]) fun _ _ _ => by simp [encField, coeffs]; rfl

theorem encFieldVec_zero_eq (h n : Nat) :
    encFieldVec (fun (_ : Fin n) (_ : Fin h) => (0 : ZMod 2)) = List.replicate (n * h) false := by
  induction n with
  | zero => simp [encFieldVec, encVec]
  | succ n ih =>
    simp only [encFieldVec, encVec, List.ofFn_succ, List.flatten_cons, Nat.succ_mul]
    rw [show (List.ofFn fun (_ : Fin n) => encField (fun _ : Fin h => (0 : ZMod 2))).flatten =
        List.replicate (n * h) false from ih, encField_zero_eq, ← List.replicate_add, Nat.add_comm]

theorem encFieldMat_zero_eq (h m n : Nat) :
    encFieldMat (fun (_ : Fin m) (_ : Fin n) (_ : Fin h) => (0 : ZMod 2)) =
      List.replicate (m * (n * h)) false := by
  induction m with
  | zero => simp [encFieldMat, encVec]
  | succ m ih =>
    simp only [encFieldMat, encVec, List.ofFn_succ, List.flatten_cons, Nat.succ_mul]
    rw [show (List.ofFn fun (_ : Fin m) =>
        encFieldVec (fun (_ : Fin n) (_ : Fin h) => (0 : ZMod 2))).flatten =
        List.replicate (m * (n * h)) false from ih, encFieldVec_zero_eq, ← List.replicate_add, Nat.add_comm]

theorem encOptVec_get_w {A : Type} {s : A → List Bool} {β : A → Type} {n w : A → Nat}
    (enc : ∀ a, β a → List Bool) (henc : ∀ a x, (enc a x).length = w a)
    {xs : ∀ a, Fin (n a) → Option (β a)} (hw : Counts s w)
    (hxs : Writes s (fun a => encOptVec (w a) (enc a) (xs a)))
    (i : ∀ a, Fin (n a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => encOpt (w a) ((xs a (i a)).map (enc a))) :=
  Writes.encVec_get (n := n) (w := fun a => w a + 1)
    (f := fun a j => encOpt (w a) ((xs a j).map (enc a)))
    (Counts.add hw (Counts.constant s 1))
    (fun a j => encOpt_length _ _ fun b hb => by
      cases h : xs a j with
      | none => rw [h] at hb; cases hb
      | some x => rw [h, Option.map_some, Option.some.injEq] at hb; rw [← hb, henc])
    (hxs.eq fun _ => rfl) i hi

theorem encOpt_getD_w {A : Type} {s : A → List Bool} {β : A → Type} {w : A → Nat}
    (enc : ∀ a, β a → List Bool) (dflt : ∀ a, β a)
    (hdflt : ∀ a, enc a (dflt a) = List.replicate (w a) false)
    {o : ∀ a, Option (β a)} (ho : Writes s (fun a => encOpt (w a) ((o a).map (enc a)))) :
    Writes s (fun a => enc a ((o a).getD (dflt a))) :=
  (Writes.encOpt_payload ho).eq fun a => by cases o a with
    | none => exact (hdflt a).symm
    | some _ => rfl

theorem encOpt_case_w {A : Type} {s : A → List Bool} {β : A → Type} {w : A → Nat}
    {enc : ∀ a, β a → List Bool} (dflt : ∀ a, β a)
    {o : ∀ a, Option (β a)} (ho : Writes s (fun a => encOpt (w a) ((o a).map (enc a))))
    {g : ∀ a, β a → List Bool} (hg : Writes s (fun a => g a ((o a).getD (dflt a))))
    {hnone : A → List Bool} (hn : Writes s hnone) :
    Writes s (fun a => match o a with | none => hnone a | some x => g a x) :=
  (Writes.branch (Writes.encOpt_isSome ho) hg hn).eq fun a => by cases o a <;> rfl

theorem encFieldMat_row {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {m n : A → Nat}
    (hn : Counts s n) {M : ∀ a, Fin (m a) → Fin (n a) → Coefficients (ctx.h a)}
    (hM : Writes s (fun a => encFieldMat (M a)))
    (i : ∀ a, Fin (m a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => encFieldVec (M a (i a))) :=
  Writes.encVec_get (n := m) (w := fun a => n a * ctx.h a)
    (f := fun a r => encFieldVec (M a r)) (Counts.mul hn ctx.hh)
    (fun _ _ => encFieldVec_length _) (hM.eq fun _ => rfl) i hi

theorem encFieldVec_eq_test {A : Type} {s : A → List Bool} {h n : A → Nat}
    {p q : ∀ a, Fin (n a) → Coefficients (h a)}
    (hp : Writes s (fun a => encFieldVec (p a)))
    (hq : Writes s (fun a => encFieldVec (q a))) :
    Tests s (fun a => (List.finRange (n a)).all fun i => decide (coeffs (p a i) = coeffs (q a i))) := by
  refine (hp.equalWord hq).same fun a => ?_
  have aux : ∀ (m : Nat) (u v : Fin m → List Bool), (∀ i, (u i).length = h a) → (∀ i, (v i).length = h a) →
      decide (encVec u = encVec v) = (List.finRange m).all fun i => decide (u i = v i) := by
    intro m; induction m with
    | zero => intro _ _ _ _; simp [encVec]
    | succ m ih =>
      intro u v hu hv
      simp only [encVec, List.ofFn_succ, List.flatten_cons, List.finRange_succ, List.all_cons, List.all_map]
      have hih := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => hu i.succ) (fun i => hv i.succ)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      rw [show (u 0 ++ (List.ofFn fun i => u i.succ).flatten = v 0 ++ (List.ofFn fun i => v i.succ).flatten) ↔
          (u 0 = v 0 ∧ (List.ofFn fun i => u i.succ).flatten = (List.ofFn fun i => v i.succ).flatten) from
        ⟨fun heq => List.append_inj heq (by rw [hu, hv]), fun ⟨h1, h2⟩ => congrArg₂ (· ++ ·) h1 h2⟩]
      refine and_congr_right fun _ => ?_
      rw [← decide_eq_true_iff (p := (List.ofFn fun i => u i.succ).flatten = (List.ofFn fun i => v i.succ).flatten)]
      exact Bool.eq_iff_iff.mp hih
  exact aux (n a) (fun i => coeffs (p a i)) (fun i => coeffs (q a i))
    (fun _ => encField_length _) (fun _ => encField_length _)

end OptionHelpers

section PolyWriters

private abbrev binOps (h : Nat) (m : Coefficients h) := RingOps.ofBinary h m

private theorem ndec {p : Prop} [Decidable p] (h : ¬ p) : ¬ (decide p = true) :=
  fun e => h (of_decide_eq_true e)

private theorem polyLen_le_width {α : Type} (R : RingOps α) {M : Nat} (p : Fin M → α) :
    polyLen R p ≤ M := Nat.sub_le _ _

theorem polyLen_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {p : ∀ a, Fin (M a) → Coefficients (ctx.h a)}
    (hp : Writes s (fun a => encFieldVec (p a))) :
    Counts s (fun a => polyLen (binOps (ctx.h a) (ctx.modulus a)) (p a)) := by
  have hf : Counts s (fun a => findFirst fun i : Fin (M a) =>
      !decide (coeffs (p a ⟨M a - 1 - i.val, by omega⟩) = coeffs (fun _ : Fin (ctx.h a) => (0 : ZMod 2)))) := by
    refine Counts.findFirst_w hM _ ?_
    have hMr := Counts.row hM M
    have hi := Counts.column s M
    have hidx := Counts.sub (Counts.sub hMr (Counts.constant _ 1)) hi
    have hc := encFieldVec_get (ctx.row M) (hp.row M) (fun z => ⟨M z.1 - 1 - z.2.val, by omega⟩) hidx
    exact (hc.equalWord (fast_zero_writer (ctx.row M))).not.same fun _ => rfl
  exact (Counts.sub hM hf).same fun _ => rfl

theorem polyZero_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) :
    Writes s (fun a => encFieldVec (polyZero (binOps (ctx.h a) (ctx.modulus a)) (M a))) :=
  Writes.encVec_w hM _ (fast_zero_writer (ctx.row M))

theorem polyOne_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) :
    Writes s (fun a => encFieldVec (polyOne (binOps (ctx.h a) (ctx.modulus a)) (M a))) := by
  refine Writes.encVec_w hM _ ?_
  exact (Writes.branch ((Counts.column s M).equal (Counts.constant _ 0))
    (fast_one_writer (ctx.row M)) (fast_zero_writer (ctx.row M))).eq fun z => by
    unfold polyOne; by_cases h : z.2.val = 0
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]; rfl
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]; rfl

theorem polyX_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) :
    Writes s (fun a => encFieldVec (polyX (binOps (ctx.h a) (ctx.modulus a)) (M a))) := by
  refine Writes.encVec_w hM _ ?_
  exact (Writes.branch ((Counts.column s M).equal (Counts.constant _ 1))
    (fast_one_writer (ctx.row M)) (fast_zero_writer (ctx.row M))).eq fun z => by
    unfold polyX; by_cases h : z.2.val = 1
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]; rfl
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]; rfl

theorem polyAdd_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {p q : ∀ a, Fin (M a) → Coefficients (ctx.h a)}
    (hp : Writes s (fun a => encFieldVec (p a)))
    (hq : Writes s (fun a => encFieldVec (q a))) :
    Writes s (fun a => encFieldVec (polyAdd (binOps (ctx.h a) (ctx.modulus a)) (p a) (q a))) := by
  refine Writes.encVec_w hM _ ?_
  have hi := Counts.column s M
  exact fast_add_writer (ctx.row M) (encFieldVec_get (ctx.row M) (hp.row M) (fun z => z.2) hi)
    (encFieldVec_get (ctx.row M) (hq.row M) (fun z => z.2) hi)

theorem polyScale_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {c : ∀ a, Coefficients (ctx.h a)}
    {p : ∀ a, Fin (M a) → Coefficients (ctx.h a)}
    (hc : Writes s (fun a => encField (c a)))
    (hp : Writes s (fun a => encFieldVec (p a))) :
    Writes s (fun a => encFieldVec (polyScale (binOps (ctx.h a) (ctx.modulus a)) (c a) (p a))) := by
  refine Writes.encVec_w hM _ ?_
  exact fast_multiply_writer (ctx.row M) (hc.row M)
    (encFieldVec_get (ctx.row M) (hp.row M) (fun z => z.2) (Counts.column s M))

private def hornerIter {h M : Nat} (m : Coefficients h) (p : Fin M → Coefficients h)
    (x : Coefficients h) : Nat → Coefficients h
  | 0 => (binOps h m).zero
  | k + 1 =>
    let R := binOps h m
    if hk : k < M then R.add (p ⟨M - 1 - k, by omega⟩) (R.mul x (hornerIter m p x k))
    else hornerIter m p x k

private theorem hornerIter_eq_drop {h M : Nat} (m : Coefficients h) (p : Fin M → Coefficients h)
    (x : Coefficients h) : ∀ k ≤ M,
    hornerIter m p x k =
      ((List.ofFn p).drop (M - k)).foldr (fun c acc => (binOps h m).add c ((binOps h m).mul x acc))
        (binOps h m).zero := by
  intro k; induction k with
  | zero => intro _; rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]; rfl
  | succ k ih =>
    intro hk
    have hlt : k < M := by omega
    have hd : M - (k + 1) < (List.ofFn p).length := by simp; omega
    rw [hornerIter, dite_eq_left hlt, List.drop_eq_getElem_cons hd, List.foldr_cons, List.getElem_ofFn,
      show M - (k + 1) + 1 = M - k by omega, ih (by omega)]
    exact congrArg (fun j => (binOps h m).add (p j) _) (Fin.ext (by dsimp only; omega))

theorem polyEval_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {p : ∀ a, Fin (M a) → Coefficients (ctx.h a)}
    {x : ∀ a, Coefficients (ctx.h a)}
    (hp : Writes s (fun a => encFieldVec (p a)))
    (hx : Writes s (fun a => encField (x a))) :
    Writes s (fun a => encField (polyEval (binOps (ctx.h a) (ctx.modulus a)) (p a) (x a))) := by
  let st (a : A) (k : Nat) := encField (hornerIter (ctx.modulus a) (p a) (x a) k)
  have hiter : Writes s (fun a => st a (M a)) := by
    refine Writes.countdown hM st (fast_zero_writer ctx) ?_ fun _ _ _ => by simp [st, encField_length]
    intro u src left cur
    let ctx' := ctx.pull Sigma.fst src
    have hpi := encFieldVec_get ctx' (n := fun z => M z.1) (hp.pull Sigma.fst src)
      (fun z => ⟨M z.1 - (z.2.val + 1), by have := z.2.isLt; omega⟩) left
    refine (fast_add_writer ctx' hpi (fast_multiply_writer ctx' (hx.pull Sigma.fst src) cur)).eq fun z => ?_
    change _ = encField (hornerIter (ctx.modulus z.1) (p z.1) (x z.1) (z.2.val + 1))
    rw [hornerIter, dite_eq_left z.2.isLt]
    exact congrArg (fun j => encField ((binOps (ctx.h z.1) (ctx.modulus z.1)).add (p z.1 j) _))
      (Fin.ext (by dsimp only; omega))
  exact hiter.eq fun a => by
    simp only [st, polyEval, hornerIter_eq_drop _ _ _ (M a) le_rfl, Nat.sub_self, List.drop_zero]

theorem polyMul_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {p q : ∀ a, Fin (M a) → Coefficients (ctx.h a)}
    (hp : Writes s (fun a => encFieldVec (p a)))
    (hq : Writes s (fun a => encFieldVec (q a))) :
    Writes s (fun a => encFieldVec (polyMul (binOps (ctx.h a) (ctx.modulus a)) (p a) (q a))) := by
  let twoM (a : A) := 2 * M a
  refine Writes.encVec_w (Counts.mul (Counts.constant s 2) hM) _ ?_
  let ctx1 := ctx.row twoM
  have hM1 := Counts.row hM twoM
  refine vecSum_writer ctx1 hM1 ?_
  refine Writes.encVec_w hM1 _ ?_
  let ctx2 := ctx1.row (fun z => M z.1)
  have hM2 := Counts.row hM1 (fun z => M z.1)
  have hk := Counts.row (Counts.column s twoM) (fun z => M z.1)
  have hi := Counts.column (rowInput s twoM) (fun z => M z.1)
  have hdiff := Counts.sub hk hi
  have hcond := Tests.and (Counts.le hi hk) (Counts.lt hdiff hM2)
  have hpi := encFieldVec_get ctx2 ((hp.row twoM).row _) (fun w => w.2) hi
  have hqj := encFieldVec_getD ctx2 hM2 ((hq.row twoM).row _) hdiff
  refine (Writes.branch hcond (fast_multiply_writer ctx2 hpi hqj) (fast_zero_writer ctx2)).eq fun w => ?_
  by_cases hc : w.2.val ≤ w.1.2.val ∧ w.1.2.val - w.2.val < M w.1.1
  · simp only [Bool.and_self,
      hc.2, ↓reduceDIte, hc]; rfl
  · have hbf : (decide (w.2.val ≤ w.1.2.val) && decide (w.1.2.val - w.2.val < M w.1.1)) = false := by
      cases h1 : decide (w.2.val ≤ w.1.2.val)
      · rfl
      · cases h2 : decide (w.1.2.val - w.2.val < M w.1.1)
        · rfl
        · exact (hc ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩).elim
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]; rfl

theorem polyDivStep_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {b a : ∀ u, Fin (M u) → Coefficients (ctx.h u)}
    (hb : Writes s (fun u => encFieldVec (b u)))
    (ha : Writes s (fun u => encFieldVec (a u))) :
    Writes s (fun u => encFieldVec (polyDivStep (binOps (ctx.h u) (ctx.modulus u)) (b u) (a u))) := by
  have hda := polyLen_writer ctx hM ha
  have hdb := polyLen_writer ctx hM hb
  let P (u : A) := 0 < polyLen (binOps (ctx.h u) (ctx.modulus u)) (b u) ∧
    polyLen (binOps (ctx.h u) (ctx.modulus u)) (b u) ≤
      polyLen (binOps (ctx.h u) (ctx.modulus u)) (a u)
  have hcond : Tests s (fun u => decide (P u)) :=
    (Tests.and (Counts.lt (Counts.constant s 0) hdb) (Counts.le hdb hda)).same fun u => by
      simp [P, Bool.decide_and]
  refine Writes.decideCases hcond ?_ ?_
  · let ctx1 := ctx.reindex (Subtype.val : {u : A // P u} → A)
    have hM1 := Writes.reindex hM (Subtype.val : {u : A // P u} → A)
    have hda1 := Writes.reindex hda (Subtype.val : {u : A // P u} → A)
    have hdb1 := Writes.reindex hdb (Subtype.val : {u : A // P u} → A)
    have ha1 := Writes.reindex ha (Subtype.val : {u : A // P u} → A)
    have hb1 := Writes.reindex hb (Subtype.val : {u : A // P u} → A)
    have hda_lt : ∀ z : {u : A // P u}, polyLen (binOps (ctx.h z.1) (ctx.modulus z.1)) (a z.1) - 1 < M z.1 :=
      fun z => by have h1 := polyLen_le_width (binOps (ctx.h z.1) (ctx.modulus z.1)) (a z.1); have h2 : P z.1 := z.2; dsimp only [P] at h2; omega
    have hdb_lt : ∀ z : {u : A // P u}, polyLen (binOps (ctx.h z.1) (ctx.modulus z.1)) (b z.1) - 1 < M z.1 :=
      fun z => by have h1 := polyLen_le_width (binOps (ctx.h z.1) (ctx.modulus z.1)) (b z.1); have h2 : P z.1 := z.2; dsimp only [P] at h2; omega
    have hlcA := encFieldVec_get ctx1 ha1 (fun z => ⟨_, hda_lt z⟩) (Counts.sub hda1 (Counts.constant _ 1))
    have hlcB := encFieldVec_get ctx1 hb1 (fun z => ⟨_, hdb_lt z⟩) (Counts.sub hdb1 (Counts.constant _ 1))
    have hfac := fast_multiply_writer ctx1 hlcA (fast_inverse_writer ctx1 hlcB)
    have hsh := Counts.sub hda1 hdb1
    refine Writes.encVec_w hM1 _ ?_
    let ctx2 := ctx1.row (fun z => M z.1)
    have hi := Counts.column (fun z : {u : A // P u} => s z.1) (fun z => M z.1)
    have hsh2 := Counts.row hsh (fun z => M z.1)
    have hai := encFieldVec_get ctx2 (ha1.row _) (fun w => w.2) hi
    have hbi := encFieldVec_getD ctx2 (Counts.row hM1 _) (hb1.row _) (Counts.sub hi hsh2)
    have hsub := fast_add_writer ctx2 hai (fast_multiply_writer ctx2 (hfac.row _) hbi)
    refine (Writes.branch (Counts.le hsh2 hi) hsub hai).eq fun w => ?_
    unfold polyDivStep; rw [dite_eq_left w.1.2]
    by_cases hs : polyLen (binOps (ctx.h w.1.1) (ctx.modulus w.1.1)) (a w.1.1) -
        polyLen (binOps (ctx.h w.1.1) (ctx.modulus w.1.1)) (b w.1.1) ≤ w.2.val
    · have hlt : w.2.val - (polyLen (binOps (ctx.h w.1.1) (ctx.modulus w.1.1)) (a w.1.1) -
          polyLen (binOps (ctx.h w.1.1) (ctx.modulus w.1.1)) (b w.1.1)) < M w.1.1 := by
        have hwlt : w.2.val < M w.1.1 := w.2.isLt; omega
      simp only [hs, ↓reduceDIte, hlt]; rfl
    · simp only [hs, ↓reduceDIte]; rfl
  · exact (Writes.reindex ha Subtype.val).eq fun z => by
      unfold polyDivStep
      rw [dite_eq_right z.2]

theorem polyMod_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {a b : ∀ u, Fin (M u) → Coefficients (ctx.h u)}
    (ha : Writes s (fun u => encFieldVec (a u)))
    (hb : Writes s (fun u => encFieldVec (b u))) :
    Writes s (fun u => encFieldVec (polyMod (binOps (ctx.h u) (ctx.modulus u)) (a u) (b u))) := by
  let st (u : A) (k : Nat) := encFieldVec (polyModIter (binOps (ctx.h u) (ctx.modulus u)) (b u) (a u) k)
  refine Writes.boundedSteps hM (Counts.mul hM ctx.hh) st ha ?_ fun _ _ _ => by simp [st, encFieldVec_length]
  intro u src _ cur
  exact polyDivStep_writer (ctx.pull Sigma.fst src) (Counts.pull hM Sigma.fst src) (hb.pull Sigma.fst src) cur

theorem polyGcd_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {a b : ∀ u, Fin (M u) → Coefficients (ctx.h u)}
    (ha : Writes s (fun u => encFieldVec (a u)))
    (hb : Writes s (fun u => encFieldVec (b u))) :
    Writes s (fun u => encFieldVec (polyGcd (binOps (ctx.h u) (ctx.modulus u)) (a u) (b u))) := by
  let st (u : A) (k : Nat) :=
    let p := polyGcdIter (binOps (ctx.h u) (ctx.modulus u)) (a u, b u) k
    encFieldVec p.1 ++ encFieldVec p.2
  have hiter : Writes s (fun u => st u (M u + 1)) := by
    refine Writes.boundedSteps (Counts.add hM (Counts.constant s 1))
      (Counts.mul (Counts.constant s 2) (Counts.mul hM ctx.hh)) st (ha.append hb) ?_ fun u _ _ => by
      simp only [st, List.length_append, encFieldVec_length]; omega
    intro u src _ cur
    let ctx' := ctx.pull Sigma.fst src
    have hM' := Counts.pull hM Sigma.fst src
    have hw := Counts.mul hM' ctx'.hh
    have hp1 : Writes u (fun z => encFieldVec (polyGcdIter (binOps (ctx.h z.1) (ctx.modulus z.1)) (a z.1, b z.1) z.2.val).1) :=
      (cur.take hw).eq fun _ => List.take_left' (encFieldVec_length _)
    have hp2 : Writes u (fun z => encFieldVec (polyGcdIter (binOps (ctx.h z.1) (ctx.modulus z.1)) (a z.1, b z.1) z.2.val).2) :=
      (cur.drop hw).eq fun _ => List.drop_left' (encFieldVec_length _)
    have hzero := (polyLen_writer ctx' hM' hp2).equal (Counts.constant u 0)
    refine (Writes.branch hzero cur (hp2.append (polyMod_writer ctx' hM' hp1 hp2))).eq fun z => ?_
    change _ = encFieldVec (polyGcdStep _ _).1 ++ encFieldVec (polyGcdStep _ _).2
    dsimp only [ctx', BinaryCtx.pull]
    unfold polyGcdStep
    dsimp only [st]
    split_ifs <;> first | rfl | exact (by simp_all : False).elim
  exact (hiter.take (Counts.mul hM ctx.hh)).eq fun _ => List.take_left' (encFieldVec_length _)

theorem polyFrobStep_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {f a : ∀ u, Fin (M u) → Coefficients (ctx.h u)}
    (hf : Writes s (fun u => encFieldVec (f u)))
    (ha : Writes s (fun u => encFieldVec (a u))) :
    Writes s (fun u => encFieldVec (polyFrobStep (binOps (ctx.h u) (ctx.modulus u)) (f u) (a u))) := by
  let twoM (u : A) := 2 * M u
  have h2M := Counts.mul (Counts.constant s 2) hM
  have hsq := polyMul_writer ctx hM ha ha
  have hfPad : Writes s (fun u => encFieldVec fun i : Fin (twoM u) =>
      if hi : i.val < M u then f u ⟨i.val, hi⟩ else (binOps (ctx.h u) (ctx.modulus u)).zero) :=
    Writes.encVec_w h2M _ (encFieldVec_getD (ctx.row twoM) (Counts.row hM twoM) (hf.row twoM) (Counts.column s twoM))
  have hrem := polyMod_writer ctx h2M hsq hfPad
  refine Writes.encVec_w hM _ ?_
  exact (encFieldVec_get (ctx.row M) (hrem.row M) (fun z => ⟨z.2.val, by have := z.2.isLt; omega⟩)
    (Counts.column s M)).eq fun _ => rfl

theorem polyFrobPow_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M k : A → Nat}
    (hM : Counts s M) (hk : Counts s k) {f a : ∀ u, Fin (M u) → Coefficients (ctx.h u)}
    (hf : Writes s (fun u => encFieldVec (f u)))
    (ha : Writes s (fun u => encFieldVec (a u))) :
    Writes s (fun u => encFieldVec (polyFrobPow (binOps (ctx.h u) (ctx.modulus u)) (f u) (a u) (k u))) := by
  let st (u : A) (t : Nat) := encFieldVec (polyFrobPow (binOps (ctx.h u) (ctx.modulus u)) (f u) (a u) t)
  refine Writes.boundedSteps hk (Counts.mul hM ctx.hh) st ha ?_ fun _ _ _ => by simp [st, encFieldVec_length]
  intro u src _ cur
  exact polyFrobStep_writer (ctx.pull Sigma.fst src) (Counts.pull hM Sigma.fst src) (hf.pull Sigma.fst src) cur

theorem polyTrace_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {f : ∀ u, Fin (M u) → Coefficients (ctx.h u)}
    {r : ∀ u, Coefficients (ctx.h u)}
    (hf : Writes s (fun u => encFieldVec (f u)))
    (hr : Writes s (fun u => encField (r u))) :
    Writes s (fun u => encFieldVec (polyTrace (binOps (ctx.h u) (ctx.modulus u)) (ctx.h u) (f u) (r u))) := by
  let rx (u : A) := polyScale (binOps (ctx.h u) (ctx.modulus u)) (r u) (polyX (binOps (ctx.h u) (ctx.modulus u)) (M u))
  let st (u : A) (k : Nat) :=
    let p := polyTraceIter (binOps (ctx.h u) (ctx.modulus u)) (f u) (rx u) k
    encFieldVec p.1 ++ encFieldVec p.2
  have hrx : Writes s (fun u => encFieldVec (rx u)) := polyScale_writer ctx hM hr (polyX_writer ctx hM)
  have hinit : Writes s (fun u => st u 0) := (polyZero_writer ctx hM).append (polyMod_writer ctx hM hrx hf)
  have hiter : Writes s (fun u => st u (ctx.h u)) := by
    refine Writes.boundedSteps ctx.hh (Counts.mul (Counts.constant s 2) (Counts.mul hM ctx.hh))
      st hinit ?_ fun _ _ _ => by simp only [st, List.length_append, encFieldVec_length]; omega
    intro u src _ cur
    let ctx' := ctx.pull Sigma.fst src
    have hM' := Counts.pull hM Sigma.fst src
    have hw := Counts.mul hM' ctx'.hh
    have h1 : Writes u (fun z => encFieldVec (polyTraceIter (binOps (ctx.h z.1) (ctx.modulus z.1)) (f z.1) (rx z.1) z.2.val).1) :=
      (cur.take hw).eq fun _ => List.take_left' (encFieldVec_length _)
    have h2 : Writes u (fun z => encFieldVec (polyTraceIter (binOps (ctx.h z.1) (ctx.modulus z.1)) (f z.1) (rx z.1) z.2.val).2) :=
      (cur.drop hw).eq fun _ => List.drop_left' (encFieldVec_length _)
    exact (polyAdd_writer ctx' hM' h1 h2).append (polyFrobStep_writer ctx' hM' (hf.pull Sigma.fst src) h2)
  exact (hiter.take (Counts.mul hM ctx.hh)).eq fun _ => List.take_left' (encFieldVec_length _)

private abbrev encPoly {h M : Nat} (p : Fin M → Coefficients h) := encFieldVec p

theorem czRound_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M : A → Nat}
    (hM : Counts s M) {r : ∀ u, Coefficients (ctx.h u)}
    {st : ∀ u, Fin (M u) → Option (Fin (M u) → Coefficients (ctx.h u))}
    (hr : Writes s (fun u => encField (r u)))
    (hst : Writes s (fun u => encOptVec (M u * ctx.h u) encFieldVec (st u))) :
    Writes s (fun u => encOptVec (M u * ctx.h u) encFieldVec
      (czRound (binOps (ctx.h u) (ctx.modulus u)) (ctx.h u) (r u) (st u))) := by
  let twoM (u : A) := 2 * M u
  have h2M := Counts.mul (Counts.constant s 2) hM
  have hw := Counts.mul hM ctx.hh
  refine Writes.compactOpt_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _) h2M hM hw ?_
  refine Writes.encVec_w h2M _ ?_
  let ctx1 := ctx.row twoM
  have hM1 := Counts.row hM twoM
  have hw1 := Counts.mul hM1 ctx1.hh
  have hidx := Counts.column s twoM
  have hi := Counts.div hidx (Counts.constant _ 2)
  have hslot := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _)
    hw1 (hst.row twoM) (fun z => ⟨z.2.val / 2, by have := z.2.isLt; dsimp only [twoM] at this; omega⟩) hi
  let dflt : ∀ z : Rows twoM, Fin (M z.1) → Coefficients (ctx.h z.1) := fun _ _ _ => 0
  have hg := encOpt_getD_w (fun _ => encFieldVec) dflt (fun z => encFieldVec_zero_eq _ _) hslot
  have htr := polyTrace_writer ctx1 hM1 hg (hr.row twoM)
  let rhs (z : Rows twoM) : Fin (M z.1) → Coefficients (ctx.h z.1) :=
    let tr := polyTrace (binOps (ctx.h z.1) (ctx.modulus z.1)) (ctx.h z.1)
      ((st z.1 ⟨z.2.val / 2, by have := z.2.isLt; dsimp only [twoM] at this; omega⟩).getD (dflt z)) (r z.1)
    if z.2.val % 2 = 0 then tr else polyAdd (binOps (ctx.h z.1) (ctx.modulus z.1)) tr (polyOne (binOps (ctx.h z.1) (ctx.modulus z.1)) (M z.1))
  have hrhs : Writes (rowInput s twoM) (fun z => encFieldVec (rhs z)) :=
    (Writes.branch ((Counts.mod hidx (Counts.constant _ 2)).equal (Counts.constant _ 0))
      htr (polyAdd_writer ctx1 hM1 htr (polyOne_writer ctx1 hM1))).eq fun z => by
      by_cases h : z.2.val % 2 = 0
      · rw [decide_eq_true h, ite_eq_left rfl]; simp only [rhs, ite_eq_left h]; rfl
      · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; simp only [rhs, ite_eq_right h]; rfl
  have hpart := polyGcd_writer ctx1 hM1 hg hrhs
  have hkeep := Counts.le (Counts.constant _ 2) (polyLen_writer ctx1 hM1 hpart)
  have hsome := Writes.branch hkeep (Writes.encOpt_some (w := fun z => M z.1 * ctx.h z.1) hpart)
    (Writes.encOpt_none hw1)
  refine (Writes.branch (Writes.encOpt_isSome hslot) hsome (Writes.encOpt_none hw1)).eq fun z => ?_
  dsimp only
  cases hs : st z.1 ⟨z.2.val / 2, by have := z.2.isLt; dsimp only [twoM] at this; omega⟩ with
  | none => rfl
  | some g =>
    simp only [Option.getD_some]
    by_cases hp : z.2.val % 2 = 0
    · dsimp only [ctx1, BinaryCtx.row] at *
      have hrhs_eq : rhs z = polyTrace (binOps (ctx.h z.1) (ctx.modulus z.1)) (ctx.h z.1) g (r z.1) := by
        simp only [rhs, hs, Option.getD_some, ite_eq_left hp]
      rw [ite_eq_left hp]
      change (if decide (2 ≤ polyLen _ (polyGcd _ _ (rhs z))) = true then _ else _) = _
      rw [hrhs_eq]
      split_ifs <;> first | rfl | exact (by simp_all : False).elim
    · dsimp only [ctx1, BinaryCtx.row] at *
      have hrhs_eq : rhs z = polyAdd (binOps (ctx.h z.1) (ctx.modulus z.1))
          (polyTrace (binOps (ctx.h z.1) (ctx.modulus z.1)) (ctx.h z.1) g (r z.1))
          (polyOne (binOps (ctx.h z.1) (ctx.modulus z.1)) (M z.1)) := by
        simp only [rhs, hs, Option.getD_some, ite_eq_right hp]
      rw [ite_eq_right hp]
      change (if decide (2 ≤ polyLen _ (polyGcd _ _ (rhs z))) = true then _ else _) = _
      rw [hrhs_eq]
      split_ifs <;> first | rfl | exact (by simp_all : False).elim

theorem czRoots_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {M t : A → Nat}
    (hM : Counts s M) (ht : Counts s t)
    {rs : ∀ u, Fin (t u) → Coefficients (ctx.h u)}
    {f : ∀ u, Fin (M u) → Coefficients (ctx.h u)}
    (hrs : Writes s (fun u => encFieldVec (rs u)))
    (hf : Writes s (fun u => encFieldVec (f u))) :
    Writes s (fun u => encOptVec (ctx.h u) encField
      (czRoots (binOps (ctx.h u) (ctx.modulus u)) (ctx.h u) (rs u) (f u))) := by
  have htriv := Counts.le (polyLen_writer ctx hM hf) (Counts.constant s 1)
  have hnoneAll : Writes s (fun u => encOptVec (ctx.h u) encField (fun _ : Fin (M u) => (none : Option (Coefficients (ctx.h u))))) :=
    Writes.encVec_w hM _ (Writes.encOpt_none (ctx.hh.row M))
  let R (u : A) := binOps (ctx.h u) (ctx.modulus u)
  let g (u : A) := polyGcd (R u) (f u) (polyAdd (R u) (polyFrobPow (R u) (f u) (polyX (R u) (M u)) (ctx.h u)) (polyX (R u) (M u)))
  have hg : Writes s (fun u => encFieldVec (g u)) :=
    polyGcd_writer ctx hM hf (polyAdd_writer ctx hM
      (polyFrobPow_writer ctx hM ctx.hh hf (polyX_writer ctx hM)) (polyX_writer ctx hM))
  let init (u : A) : Fin (M u) → Option (Fin (M u) → Coefficients (ctx.h u)) :=
    fun i => if i.val = 0 ∧ 2 ≤ polyLen (R u) (g u) then some (g u) else none
  have hw := Counts.mul hM ctx.hh
  have hinit : Writes s (fun u => encOptVec (M u * ctx.h u) encFieldVec (init u)) := by
    refine Writes.encVec_w hM _ ?_
    have hc := Tests.and ((Counts.column s M).equal (Counts.constant _ 0))
      (Counts.le (Counts.constant _ 2) (Counts.row (polyLen_writer ctx hM hg) M))
    refine (Writes.branch hc (Writes.encOpt_some (w := fun z => M z.1 * ctx.h z.1) (hg.row M))
      (Writes.encOpt_none (Counts.row hw M))).eq fun z => ?_
    unfold init; by_cases h : z.2.val = 0 ∧ 2 ≤ polyLen (R z.1) (g z.1)
    · rw [ite_eq_left (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩), ite_eq_left h]; rfl
    · rw [ite_eq_right (fun e => h (let ⟨e1, e2⟩ := Bool.and_eq_true _ _ |>.mp e; ⟨of_decide_eq_true e1, of_decide_eq_true e2⟩)),
        ite_eq_right h]; rfl
  let st (u : A) (k : Nat) := encOptVec (M u * ctx.h u) encFieldVec (czIter (R u) (ctx.h u) (rs u) (init u) k)
  have hsplit : Writes s (fun u => st u (t u)) := by
    refine Writes.boundedSteps ht (Counts.mul hM (Counts.add hw (Counts.constant s 1))) st hinit ?_ fun _ _ _ => by
      exact (encOptVec_length _ encFieldVec (fun _ => encFieldVec_length _) _).le
    intro u src idx cur
    let ctx' := ctx.pull Sigma.fst src
    have hrk := encFieldVec_get ctx' (hrs.pull Sigma.fst src) (fun z => z.2) idx
    refine (czRound_writer ctx' (Counts.pull hM Sigma.fst src) hrk cur).eq fun z => ?_
    change _ = encOptVec _ encFieldVec (czIter _ _ _ _ (z.2.val + 1))
    rw [czIter, dite_eq_left z.2.isLt]; rfl
  have hmain : Writes s (fun u => encOptVec (ctx.h u) encField fun i : Fin (M u) =>
      match czIter (R u) (ctx.h u) (rs u) (init u) (t u) i with
      | none => none
      | some p =>
        if hdeg : polyLen (R u) p = 2 then
          have hle : polyLen (R u) p ≤ M u := Nat.sub_le _ _
          some ((R u).sub (R u).zero ((R u).mul (p ⟨0, by omega⟩) ((R u).inv (p ⟨1, by omega⟩))))
        else none) := by
    refine Writes.encVec_w hM _ ?_
    let ctx1 := ctx.row M
    have hM1 := Counts.row hM M
    have hslot := encOptVec_get_w (fun _ => encFieldVec) (fun _ _ => encFieldVec_length _)
      (Counts.row hw M) (hsplit.row M) (fun z => z.2) (Counts.column s M)
    let dflt : ∀ z : Rows M, Fin (M z.1) → Coefficients (ctx.h z.1) := fun _ _ _ => 0
    have hp := encOpt_getD_w (fun _ => encFieldVec) dflt (fun z => encFieldVec_zero_eq _ _) hslot
    have hc0 := encFieldVec_getD ctx1 hM1 hp (Counts.constant _ 0)
    have hc1 := encFieldVec_getD ctx1 hM1 hp (Counts.constant _ 1)
    have hrt := fast_add_writer ctx1 (fast_zero_writer ctx1)
      (fast_multiply_writer ctx1 hc0 (fast_inverse_writer ctx1 hc1))
    have hdeg := (polyLen_writer ctx1 hM1 hp).equal (Counts.constant _ 2)
    have hsome := Writes.branch hdeg (Writes.encOpt_some (w := fun z => ctx.h z.1) hrt)
      (Writes.encOpt_none ctx1.hh)
    refine (Writes.branch (Writes.encOpt_isSome hslot) hsome (Writes.encOpt_none ctx1.hh)).eq fun z => ?_
    dsimp only [ctx1, BinaryCtx.row]
    cases h : czIter (R z.1) (ctx.h z.1) (rs z.1) (init z.1) (t z.1) z.2 with
    | none => rfl
    | some p =>
      dsimp only [Option.map_some, Option.isSome_some, Option.getD_some, R]
      split_ifs <;> first | rfl | (simp_all; done) | (have hle := polyLen_le_width (binOps (ctx.h z.1) (ctx.modulus z.1)) p; simp_all; try omega)
  refine (Writes.branch htriv hnoneAll hmain).eq fun u => ?_
  unfold czRoots; dsimp only [R, g, init]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (of_decide_eq_true h1)).elim
  · exact (h1 (decide_eq_true h3)).elim
  · congr 1; funext i
    cases czIter (binOps (ctx.h u) (ctx.modulus u)) (ctx.h u) (rs u)
        (fun i => if i.val = 0 ∧ 2 ≤ polyLen (binOps (ctx.h u) (ctx.modulus u))
          (polyGcd (binOps (ctx.h u) (ctx.modulus u)) (f u)
            (polyAdd (binOps (ctx.h u) (ctx.modulus u))
              (polyFrobPow (binOps (ctx.h u) (ctx.modulus u)) (f u)
                (polyX (binOps (ctx.h u) (ctx.modulus u)) (M u)) (ctx.h u))
              (polyX (binOps (ctx.h u) (ctx.modulus u)) (M u)))) then
          some (polyGcd (binOps (ctx.h u) (ctx.modulus u)) (f u)
            (polyAdd (binOps (ctx.h u) (ctx.modulus u))
              (polyFrobPow (binOps (ctx.h u) (ctx.modulus u)) (f u)
                (polyX (binOps (ctx.h u) (ctx.modulus u)) (M u)) (ctx.h u))
              (polyX (binOps (ctx.h u) (ctx.modulus u)) (M u)))) else none) (t u) i <;> rfl

end PolyWriters

end NPOracle.WeakList
