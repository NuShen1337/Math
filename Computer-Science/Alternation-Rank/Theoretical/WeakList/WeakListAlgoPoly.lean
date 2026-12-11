import Theoretical.WeakList.WeakListAlgo

namespace NPOracle.WeakList

open BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
open SATQueryCertificate ThresholdEncoding TodaExistential.Timed

section LinearAndPolyWriters

/-- Helper: `encField` of `vecSum (ofBinary h m) v` is bitwise XOR of the `n` vectors! -/
private theorem vecSum_binary_eq {h n : Nat} (m : Coefficients h) (v : Fin n → Coefficients h)
    (k : Fin h) : vecSum (RingOps.ofBinary h m) v k = (List.ofFn fun i : Fin n => v i k).sum := by
  induction n with
  | zero => simp [vecSum, RingOps.ofBinary]
  | succ n ih =>
    unfold vecSum
    rw [List.ofFn_succ, List.foldr_cons, List.ofFn_succ, List.sum_cons]
    exact congrArg (v 0 k + ·) (ih fun i => v i.succ)

theorem vecSum_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {n : A → Nat}
    (hn : Counts s n) {v : ∀ a, Fin (n a) → Coefficients (ctx.h a)}
    (hv : Writes s (fun a => encFieldVec (v a))) :
    Writes s (fun a => encField (vecSum (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (v a))) := by
  refine (Writes.digits ctx.hh (fun a k => coefficientCode (vecSum (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (v a) k)) ?_).eq
    fun a => rfl
  let r := ctx.h
  refine sum_writer (hn.row r) (fun z i => v z.1 i z.2) ?_ |>.same fun z => ?_
  · let r2 := fun z : Rows r => n z.1
    have hvi : Writes (rowInput (rowInput s r) r2) (fun u => encField (v u.1.1 u.2)) :=
      Writes.encVec_get (n := fun u => n u.1.1) (w := fun u => ctx.h u.1.1)
        (f := fun u i => encField (v u.1.1 i))
        ((ctx.hh.row r).row r2) (fun _ _ => encField_length _) (((hv.row r).row r2).eq fun _ => rfl)
        (fun u => u.2) (Counts.column _ r2)
    exact (hvi.bit ((Counts.column s r).row r2)).same fun u => by
      have hk : u.1.2.val < ctx.h u.1.1 := u.1.2.isLt
      simp only [encField, coeffs, List.getElem?_ofFn, dite_eq_left hk, Option.getD_some]
      exact congrArg (fun j => coefficientCode (v u.1.1 u.2 j)) (Fin.ext rfl)
  · rw [vecSum_binary_eq]

theorem ringPow_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s)
    {x : ∀ a, Coefficients (ctx.h a)} {k : A → Nat}
    (hx : Writes s (fun a => encField (x a))) (hk : Counts s k) :
    Writes s (fun a => encField (ringPow (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (x a) (k a))) := by
  let st (a : A) (t : Nat) : List Bool :=
    encField (ringPow (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (x a) t)
  refine Writes.countdown hk st (fast_one_writer ctx) ?_ fun _ _ _ => by simp [st, encField_length]
  intro u src _ cur
  exact fast_multiply_writer (ctx.pull Sigma.fst src) (hx.pull Sigma.fst src) cur

theorem encFieldVec_get {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {n : A → Nat}
    {v : ∀ a, Fin (n a) → Coefficients (ctx.h a)}
    (hv : Writes s (fun a => encFieldVec (v a)))
    (i : ∀ a, Fin (n a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => encField (v a (i a))) :=
  Writes.encVec_get (f := fun a j => encField (v a j)) ctx.hh (fun _ _ => encField_length _) hv i hi

theorem encFieldMat_get {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {m n : A → Nat}
    (hn : Counts s n) {M : ∀ a, Fin (m a) → Fin (n a) → Coefficients (ctx.h a)}
    (hM : Writes s (fun a => encFieldMat (M a)))
    (i : ∀ a, Fin (m a)) (hi : Counts s (fun a => (i a).val))
    (j : ∀ a, Fin (n a)) (hj : Counts s (fun a => (j a).val)) :
    Writes s (fun a => encField (M a (i a) (j a))) := by
  have hrow : Writes s (fun a => encFieldVec (M a (i a))) :=
    Writes.encVec_get (f := fun a r => encFieldVec (M a r)) (hn.mul ctx.hh)
      (fun _ _ => encFieldVec_length _) hM i hi
  exact encFieldVec_get ctx hrow j hj

/-- Safely read `M[r][c]` when `r : Nat` and `c : Nat` (returns `0` out of bounds). -/
theorem encFieldVec_getD {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {n : A → Nat}
    (hn : Counts s n) {v : ∀ a, Fin (n a) → Coefficients (ctx.h a)}
    (hv : Writes s (fun a => encFieldVec (v a))) {idx : A → Nat} (hidx : Counts s idx) :
    Writes s (fun a => encField (if hi : idx a < n a then v a ⟨idx a, hi⟩ else fun _ => 0)) := by
  refine Writes.decideCases (hidx.lt hn) ?_ ?_
  · exact (encFieldVec_get (ctx.reindex (Subtype.val : {a : A // idx a < n a} → A))
      (hv.reindex Subtype.val) (fun z => ⟨idx z.1, z.2⟩) (hidx.reindex Subtype.val)).eq fun z => by
      change encField (v z.1 ⟨idx z.1, z.2⟩) = _
      rw [dite_eq_left z.2]
  · exact (fast_zero_writer (ctx.reindex (Subtype.val : {a : A // ¬ idx a < n a} → A))).eq fun z => by
      change encField (fun _ => 0) = _
      rw [dite_eq_right z.2]; rfl

theorem firstNonzero_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {n : A → Nat}
    (hn : Counts s n) {row : ∀ a, Fin (n a) → Coefficients (ctx.h a)}
    (hr : Writes s (fun a => encFieldVec (row a))) :
    Counts s (fun a => firstNonzero (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (row a)) := by
  refine Counts.findFirst_w hn _ ?_
  have hz := fast_zero_writer (ctx.row n)
  have he := encFieldVec_get (ctx.row n) (hr.row n) (fun z => z.2) (Counts.column s n)
  exact (he.equalWord hz).not.same fun _ => rfl

/-- `Writes` for one Gauss–Jordan step `gjStep`. -/
theorem gjStep_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {m n r : A → Nat}
    (hm : Counts s m) (hn : Counts s n) (hr : Counts s r)
    {M : ∀ a, Fin (m a) → Fin (n a) → Coefficients (ctx.h a)}
    (hM : Writes s (fun a => encFieldMat (M a))) :
    Writes s (fun a => encFieldMat (gjStep (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (r a) (M a))) := by
  refine Writes.decideCases (hr.lt hm) ?_ ?_
  · let ctx1 := ctx.reindex (Subtype.val : {a : A // r a < m a} → A)
    let m1 := fun z : {a : A // r a < m a} => m z.1
    let n1 := fun z : {a : A // r a < m a} => n z.1
    have hn1 : Counts (fun z => s z.1) n1 := hn.reindex Subtype.val
    have hm1 : Counts (fun z => s z.1) m1 := hm.reindex Subtype.val
    have hr1 : Counts (fun z : {a : A // r a < m a} => s z.1) (fun z => r z.1) := hr.reindex Subtype.val
    have hM1 : Writes (fun z : {a : A // r a < m a} => s z.1) (fun z => encFieldMat (M z.1)) := hM.reindex Subtype.val
    have hrow : Writes (fun z : {a : A // r a < m a} => s z.1) (fun z => encFieldVec (M z.1 ⟨r z.1, z.2⟩)) :=
      Writes.encVec_get (n := m1) (w := fun z => n1 z * ctx1.h z)
        (f := fun z i => encFieldVec (M z.1 i)) (hn1.mul ctx1.hh)
        (fun _ _ => encFieldVec_length _) (hM1.eq fun _ => rfl) (fun z => ⟨r z.1, z.2⟩) hr1
    have hp : Counts (fun z : {a : A // r a < m a} => s z.1) (fun z => firstNonzero (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (M z.1 ⟨r z.1, z.2⟩)) :=
      firstNonzero_writer ctx1 hn1 hrow
    refine Writes.decideCases (hp.lt hn1) ?_ ?_
    · let U2 := {z : {a : A // r a < m a} // firstNonzero (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (M z.1 ⟨r z.1, z.2⟩) < n z.1}
      let u : U2 → List Bool := fun z => s z.1.1
      let ctx2 := ctx1.reindex (Subtype.val : U2 → _)
      have hm2 := Writes.reindex hm1 (Subtype.val : U2 → _)
      have hn2 := Writes.reindex hn1 (Subtype.val : U2 → _)
      have hr2 := Writes.reindex hr1 (Subtype.val : U2 → _)
      have hp2 := Writes.reindex hp (Subtype.val : U2 → _)
      have hM2 := Writes.reindex hM1 (Subtype.val : U2 → _)
      refine (Writes.encVec_w hm2 (fun z i => encFieldVec (gjStep (RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)) (r z.1.1) (M z.1.1) i)) ?_).eq fun _ => rfl
      refine Writes.encVec_w (hn2.row (fun z => m z.1.1))
        (fun z j => encField (gjStep (RingOps.ofBinary (ctx.h z.1.1.1) (ctx.modulus z.1.1.1)) (r z.1.1.1) (M z.1.1.1) z.2 j)) ?_
      let ctx3 := (ctx2.row (fun z => m z.1.1)).row (fun z => n z.1.1.1)
      have hn3 := (hn2.row (fun z => m z.1.1)).row (fun z => n z.1.1.1)
      have hr3 := (hr2.row (fun z => m z.1.1)).row (fun z => n z.1.1.1)
      have hp3 := (hp2.row (fun z => m z.1.1)).row (fun z => n z.1.1.1)
      have hM3 := (hM2.row (fun z => m z.1.1)).row (fun z => n z.1.1.1)
      have hi3 := (Counts.column u (fun z => m z.1.1)).row (fun z => n z.1.1.1)
      have hj3 := Counts.column (rowInput u (fun z => m z.1.1)) (fun z => n z.1.1.1)
      have hpiv := encFieldMat_get ctx3 hn3 hM3 (fun w => ⟨r w.1.1.1.1, w.1.1.1.2⟩) hr3
        (fun w => ⟨_, w.1.1.2⟩) hp3
      have hinv := fast_inverse_writer ctx3 hpiv
      have hMj := encFieldMat_get ctx3 hn3 hM3 (fun w => ⟨r w.1.1.1.1, w.1.1.1.2⟩) hr3 (fun w => w.2) hj3
      have hnorm := fast_multiply_writer ctx3 hinv hMj
      have hMij := encFieldMat_get ctx3 hn3 hM3 (fun w => w.1.2) hi3 (fun w => w.2) hj3
      have hMip := encFieldMat_get ctx3 hn3 hM3 (fun w => w.1.2) hi3 (fun w => ⟨_, w.1.1.2⟩) hp3
      have helim := fast_add_writer ctx3 hMij (fast_multiply_writer ctx3 (fast_multiply_writer ctx3 hMip hinv) hMj)
      refine (Writes.branch (hi3.equal hr3) hnorm helim).eq fun w => ?_
      unfold gjStep
      rw [dite_eq_left w.1.1.1.2, dite_eq_left w.1.1.2]
      by_cases hir : w.1.2.val = r w.1.1.1.1
      · simp only [decide_eq_true hir, ite_eq_left hir]; rfl
      · simp only [decide_eq_false hir, ite_eq_right Bool.false_ne_true, ite_eq_right hir]; rfl
    · exact hM1.reindex Subtype.val |>.eq fun z => by
        unfold gjStep; rw [dite_eq_left z.1.2, dite_eq_right z.2]
  · exact (hM.reindex Subtype.val).eq fun z => by unfold gjStep; rw [dite_eq_right z.2]

theorem gjIter_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {m n t : A → Nat}
    (hm : Counts s m) (hn : Counts s n) (ht : Counts s t)
    {M : ∀ a, Fin (m a) → Fin (n a) → Coefficients (ctx.h a)}
    (hM : Writes s (fun a => encFieldMat (M a))) :
    Writes s (fun a => encFieldMat (gjIter (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (M a) (t a))) := by
  let st (a : A) (k : Nat) := encFieldMat (gjIter (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (M a) k)
  refine Writes.boundedSteps ht ((hm.mul (hn.mul ctx.hh))) st hM ?_ fun a _ _ => by
    simp [st, encFieldMat_length]
  intro u src idx cur
  exact gjStep_writer (ctx.pull Sigma.fst src) (hm.pull Sigma.fst src) (hn.pull Sigma.fst src) idx cur

theorem gaussKernel_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) {m n : A → Nat}
    (hm : Counts s m) (hn : Counts s n)
    {M : ∀ a, Fin (m a) → Fin (n a) → Coefficients (ctx.h a)}
    (hM : Writes s (fun a => encFieldMat (M a))) :
    Writes s (fun a => encFieldVec (gaussKernel (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (M a))) := by
  let B (a : A) := gjIter (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (M a) (m a)
  have hB : Writes s (fun a => encFieldMat (B a)) := gjIter_writer ctx hm hn hm hM
  have isFree : Tests (rowInput s n) (fun z =>
      decide ((findFirst fun r : Fin (m z.1) =>
        decide (firstNonzero (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (B z.1 r) = z.2.val)) = m z.1)) := by
    have hf : Counts (rowInput s n) (fun z => findFirst fun r : Fin (m z.1) =>
        decide (firstNonzero (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (B z.1 r) = z.2.val)) := by
      refine Counts.findFirst_w (hm.row n) _ ?_
      let rm : Rows n → Nat := fun z => m z.1
      have hBr : Writes (rowInput (rowInput s n) rm) (fun w => encFieldVec (B w.1.1 w.2)) :=
        Writes.encVec_get (n := fun w => m w.1.1) (w := fun w => n w.1.1 * ctx.h w.1.1)
          (f := fun w r => encFieldVec (B w.1.1 r))
          (((hn.row n).row rm).mul ((ctx.hh.row n).row rm))
          (fun _ _ => encFieldVec_length _) (((hB.row n).row rm).eq fun _ => rfl)
          (fun w => w.2) (Counts.column _ rm)
      have hfn := firstNonzero_writer ((ctx.row n).row rm) ((hn.row n).row rm) hBr
      exact hfn.equal ((Counts.column s n).row rm)
    exact hf.equal (hm.row n)
  let freePred (a : A) (j : Fin (n a)) : Bool :=
    decide ((findFirst fun r : Fin (m a) =>
      decide (firstNonzero (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (B a r) = j.val)) = m a)
  have hfree : Counts s (fun a => findFirst (freePred a)) :=
    Counts.findFirst_w hn _ isFree
  refine Writes.encVec_w hn (fun a j => encField (gaussKernel (RingOps.ofBinary (ctx.h a) (ctx.modulus a)) (M a) j)) ?_
  have hj := Counts.column s n
  have hfr := hfree.row n
  let ctx1 := ctx.row n
  have hm1 := hm.row n
  have hn1 := hn.row n
  have hB1 := hB.row n
  have hrowIdx : Counts (rowInput s n) (fun z => findFirst fun r : Fin (m z.1) =>
      decide (firstNonzero (RingOps.ofBinary (ctx.h z.1) (ctx.modulus z.1)) (B z.1 r) = z.2.val)) := by
    refine Counts.findFirst_w hm1 _ ?_
    let rm : Rows n → Nat := fun z => m z.1
    have hBr : Writes (rowInput (rowInput s n) rm) (fun w => encFieldVec (B w.1.1 w.2)) :=
      Writes.encVec_get (n := fun w => m w.1.1) (w := fun w => n w.1.1 * ctx.h w.1.1)
        (f := fun w r => encFieldVec (B w.1.1 r))
        ((hn1.row rm).mul (ctx1.hh.row rm)) (fun _ _ => encFieldVec_length _) ((hB1.row rm).eq fun _ => rfl)
        (fun w => w.2) (Counts.column _ rm)
    exact (firstNonzero_writer (ctx1.row rm) (hn1.row rm) hBr).equal (hj.row rm)
  let U := {z : Rows n // findFirst (freePred z.1) < n z.1}
  let V := {z : Rows n // ¬ findFirst (freePred z.1) < n z.1}
  refine Writes.decideCases (hfr.lt hn1) ?_ ?_
  · have hEq : Tests (fun z : U => rowInput s n z.1)
        (fun z => decide (z.1.2.val = findFirst (freePred z.1.1))) :=
      Counts.equal (hj.reindex Subtype.val) (hfr.reindex Subtype.val)
    have hrowU : Counts (fun z : U => rowInput s n z.1) _ := hrowIdx.reindex Subtype.val
    have hmU : Counts (fun z : U => rowInput s n z.1) _ := hm1.reindex Subtype.val
    have hinner : Writes (fun z : U => rowInput s n z.1) (fun z =>
        if hr : (findFirst fun r : Fin (m z.1.1) =>
            decide (firstNonzero (RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)) (B z.1.1 r) = z.1.2.val)) < m z.1.1 then
          encField ((RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)).sub
            (RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)).zero
            (B z.1.1 ⟨_, hr⟩ ⟨findFirst (freePred z.1.1), z.2⟩))
        else encField (RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)).zero) := by
      refine Writes.decideCases (Counts.lt hrowU hmU) ?_ ?_
      · let U2 := {z : U // (findFirst fun r : Fin (m z.1.1) =>
            decide (firstNonzero (RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)) (B z.1.1 r) = z.1.2.val)) < m z.1.1}
        let ctx2 := (ctx1.reindex (Subtype.val : U → Rows n)).reindex (Subtype.val : U2 → U)
        have hent := encFieldMat_get ctx2
          (Writes.reindex (Writes.reindex hn1 (Subtype.val : U → Rows n)) (Subtype.val : U2 → U))
          (Writes.reindex (Writes.reindex hB1 (Subtype.val : U → Rows n)) (Subtype.val : U2 → U))
          (fun w => ⟨_, w.2⟩) (Writes.reindex hrowU (Subtype.val : U2 → U))
          (fun w => ⟨_, w.1.2⟩) (Writes.reindex (Writes.reindex hfr (Subtype.val : U → Rows n)) (Subtype.val : U2 → U))
        exact (fast_add_writer ctx2 (fast_zero_writer ctx2) hent).eq fun w => by
          rw [dite_eq_left w.2]; rfl
      · let V2 := {z : U // ¬ (findFirst fun r : Fin (m z.1.1) =>
            decide (firstNonzero (RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)) (B z.1.1 r) = z.1.2.val)) < m z.1.1}
        exact (fast_zero_writer ((ctx1.reindex (Subtype.val : U → Rows n)).reindex (Subtype.val : V2 → U))).eq fun w => by
          rw [dite_eq_right w.2]; rfl
    refine (Writes.branch hEq (fast_one_writer (ctx1.reindex (Subtype.val : U → Rows n))) hinner).eq fun z => ?_
    unfold gaussKernel
    rw [dite_eq_left (show findFirst (freePred z.1.1) < n z.1.1 from z.2)]
    by_cases he : z.1.2.val = findFirst (freePred z.1.1)
    · rw [decide_eq_true he, ite_eq_left rfl, show (if z.1.2.val = findFirst (freePred z.1.1) then _ else _) = _ from ite_eq_left he]
      rfl
    · rw [decide_eq_false he, ite_eq_right Bool.false_ne_true]
      dsimp only
      rw [ite_eq_right (show z.1.2.val ≠ findFirst (freePred z.1.1) from he)]
      by_cases hr : (findFirst fun r : Fin (m z.1.1) =>
          decide (firstNonzero (RingOps.ofBinary (ctx.h z.1.1) (ctx.modulus z.1.1)) (B z.1.1 r) = z.1.2.val)) < m z.1.1
      · rw [dite_eq_left hr, dite_eq_left hr]
      · rw [dite_eq_right hr, dite_eq_right hr]
  · exact (fast_zero_writer (ctx1.reindex (Subtype.val : V → Rows n))).eq fun z => by
      unfold gaussKernel
      rw [dite_eq_right (show ¬ findFirst (freePred z.1.1) < n z.1.1 from z.2)]; rfl

end LinearAndPolyWriters

end NPOracle.WeakList
