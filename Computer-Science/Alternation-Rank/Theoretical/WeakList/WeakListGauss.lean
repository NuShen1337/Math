import Theoretical.WeakList.WeakListAlgebraModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial

namespace NPOracle.WeakList

/-! ### `findFirst` and `compactOpt` -/

theorem findFirst_le {n : Nat} (p : Fin n → Bool) : findFirst p ≤ n := by
  unfold findFirst
  cases h : (List.finRange n).find? p with
  | none => exact le_rfl
  | some i => exact i.isLt.le

theorem findFirst_lt_iff {n : Nat} (p : Fin n → Bool) :
    findFirst p < n ↔ ∃ i : Fin n, p i = true := by
  unfold findFirst
  cases h : (List.finRange n).find? p with
  | none =>
    simp only [Option.elim, lt_self_iff_false, false_iff, not_exists]
    intro i hi
    exact List.find?_eq_none.mp h i (List.mem_finRange i) hi
  | some i =>
    exact ⟨fun _ => ⟨i, List.find?_some h⟩, fun _ => i.isLt⟩

theorem findFirst_spec {n : Nat} (p : Fin n → Bool) (h : findFirst p < n) :
    p ⟨findFirst p, h⟩ = true := by
  have aux : ∀ o : Option (Fin n), (List.finRange n).find? p = o →
      ∀ ho : o.elim n Fin.val < n, p ⟨o.elim n Fin.val, ho⟩ = true := by
    intro o hf ho
    cases o with
    | none => exact (Nat.lt_irrefl n ho).elim
    | some i => exact List.find?_some hf
  exact aux _ rfl h

theorem findFirst_before {n : Nat} (p : Fin n → Bool) (i : Fin n) (hi : i.val < findFirst p) :
    p i = false := by
  unfold findFirst at hi
  cases hf : (List.finRange n).find? p with
  | none =>
    have := List.find?_eq_none.mp hf i (List.mem_finRange i)
    exact Bool.eq_false_iff.mpr this
  | some j =>
    simp only [hf, Option.elim] at hi
    obtain ⟨_, k, hk, heq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hkj : k = j.val := by
      have := congrArg Fin.val heq
      simpa [List.getElem_finRange] using this
    have hp := hprev i.val (by omega)
    exact Bool.eq_false_iff.mpr (by simpa [List.getElem_finRange] using hp)

theorem findFirst_eq_iff {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    findFirst p = i.val ↔ p i = true ∧ ∀ j : Fin n, j.val < i.val → p j = false := by
  constructor
  · intro he
    have hlt : findFirst p < n := he ▸ i.isLt
    have hs := findFirst_spec p hlt
    exact ⟨by rwa [show (⟨findFirst p, hlt⟩ : Fin n) = i from Fin.ext he] at hs,
      fun j hj => findFirst_before p j (he ▸ hj)⟩
  · rintro ⟨hi, hbef⟩
    have hlt : findFirst p < n := (findFirst_lt_iff p).mpr ⟨i, hi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact Bool.false_ne_true ((hbef ⟨findFirst p, hlt⟩ h1).symm.trans (findFirst_spec p hlt))
    · exact Bool.false_ne_true ((findFirst_before p i h2).symm.trans hi)

theorem findFirst_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    findFirst p = findFirst q := by
  rw [show p = q from funext h]

theorem compactOpt_toList_eq {β : Type} {n k : Nat} (xs : Fin n → Option β)
    (hfit : ((List.ofFn xs).filterMap id).length ≤ k) :
    (List.ofFn (compactOpt k xs)).filterMap id = (List.ofFn xs).filterMap id := by
  set kept := (List.ofFn xs).filterMap id
  have aux : ∀ (l : List β) (m : Nat), l.length ≤ m →
      (List.ofFn fun i : Fin m => l[i.val]?).filterMap id = l := by
    intro l
    induction l with
    | nil =>
      intro m _
      induction m with
      | zero => rfl
      | succ m _ => simp [List.ofFn_succ]
    | cons a l ih =>
      intro m hm
      cases m with
      | zero => simp at hm
      | succ m =>
        simp only [List.ofFn_succ, Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ,
          List.getElem?_cons_succ, List.filterMap_cons, id_eq]
        exact congrArg (a :: ·) (ih m (by simpa using hm))
  exact aux kept k hfit

theorem compactOpt_mem_of_some {β : Type} {n k : Nat} {xs : Fin n → Option β} {i : Fin k} {x : β}
    (h : compactOpt k xs i = some x) : ∃ j : Fin n, xs j = some x := by
  unfold compactOpt at h
  have hmem : x ∈ (List.ofFn xs).filterMap id := List.mem_of_getElem? h
  obtain ⟨o, ho, hid⟩ := List.mem_filterMap.mp hmem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
  exact ⟨j, hid⟩

theorem compactOpt_nodup {β : Type} {n k : Nat} {xs : Fin n → Option β}
    (hnd : ((List.ofFn xs).filterMap id).Nodup) :
    ((List.ofFn (compactOpt k xs)).filterMap id).Nodup := by
  set kept := (List.ofFn xs).filterMap id
  have aux : ∀ (l : List β) (m : Nat),
      (List.ofFn fun i : Fin m => l[i.val]?).filterMap id = l.take m := by
    intro l
    induction l with
    | nil =>
      intro m
      induction m with
      | zero => rfl
      | succ m _ => simp [List.ofFn_succ]
    | cons a l ih =>
      intro m
      cases m with
      | zero => simp
      | succ m =>
        simp only [List.ofFn_succ, Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ,
          List.getElem?_cons_succ, List.filterMap_cons, id_eq, List.take_succ_cons]
        exact congrArg (a :: ·) (ih m)
  change ((List.ofFn fun i : Fin k => kept[i.val]?).filterMap id).Nodup
  rw [aux]
  exact hnd.sublist (List.take_sublist k kept)

theorem compactOpt_map' {β γ : Type} {n k : Nat} (g : β → γ) (xs : Fin n → Option β) :
    (fun i => (compactOpt k xs i).map g) = compactOpt k (fun j => (xs j).map g) := by
  funext i
  unfold compactOpt
  have h3 : ∀ l : List (Option β), (l.filterMap id).map g = l.filterMap (fun o => o.map g) := by
    intro l; induction l with
    | nil => rfl
    | cons o l ih => cases o <;> simpa [List.filterMap_cons] using ih
  have h1 : (List.ofFn (fun j => (xs j).map g)).filterMap id = (List.ofFn xs).filterMap (fun o => o.map g) := by
    rw [show List.ofFn (fun j => (xs j).map g) = (List.ofFn xs).map (Option.map g) from
        (List.map_ofFn (f := xs) (g := Option.map g)).symm,
      List.filterMap_map]
    rfl
  rw [h1, ← h3, List.getElem?_map]

theorem nodup_filterMap_of_inj {β : Type} {n : Nat} {xs : Fin n → Option β}
    (h : ∀ i j : Fin n, ∀ x : β, xs i = some x → xs j = some x → i = j) :
    ((List.ofFn xs).filterMap id).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    have htail : ((List.ofFn fun i : Fin n => xs i.succ).filterMap id).Nodup :=
      ih fun i j x hi hj => Fin.succ_injective _ (h i.succ j.succ x hi hj)
    cases h0 : xs 0 with
    | none => simpa using htail
    | some a =>
      rw [List.filterMap_cons, id_eq, List.nodup_cons]
      refine ⟨fun hm => ?_, htail⟩
      obtain ⟨o, ho, hid⟩ := List.mem_filterMap.mp hm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
      exact Fin.succ_ne_zero j (h j.succ 0 a hid h0)

/-! ### `RingOps.Hom` transfer lemmas -/

namespace RingOps.Hom

variable {α β : Type} {R : RingOps α} {S : RingOps β} {f : α → β} (hf : Hom R S f)

include hf in
theorem vecSum_eq {n : Nat} (v : Fin n → α) :
    f (vecSum R v) = vecSum S (fun i => f (v i)) := by
  unfold vecSum
  rw [show List.ofFn (fun i => f (v i)) = (List.ofFn v).map f from List.map_ofFn.symm,
    List.foldr_map]
  induction List.ofFn v with
  | nil => exact hf.map_zero
  | cons a l ih => simp only [List.foldr_cons, hf.map_add, ih]

include hf in
theorem ringPow_eq (x : α) (k : Nat) : f (ringPow R x k) = ringPow S (f x) k := by
  induction k with
  | zero => exact hf.map_one
  | succ k ih => simp only [ringPow, hf.map_mul, ih]

include hf in
theorem firstNonzero_eq {n : Nat} (row : Fin n → α) :
    firstNonzero R row = firstNonzero S (fun i => f (row i)) :=
  findFirst_congr fun i => by rw [hf.map_eq, hf.map_zero]

include hf in
theorem gjStep_eq {m n : Nat} (r : Nat) (A : Fin m → Fin n → α) (i : Fin m) (j : Fin n) :
    f (gjStep R r A i j) = gjStep S r (fun a b => f (A a b)) i j := by
  unfold gjStep; dsimp only
  split
  · rename_i hr
    simp only [hf.firstNonzero_eq]
    split
    · dsimp only; split <;> simp only [hf.map_mul, hf.map_sub, hf.map_inv]
    · rfl
  · rfl

include hf in
theorem gjIter_eq {m n : Nat} (A : Fin m → Fin n → α) (t : Nat) :
    (fun i j => f (gjIter R A t i j)) = gjIter S (fun i j => f (A i j)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i j
    simp only [gjIter, hf.gjStep_eq, ih]

include hf in
theorem gaussKernel_eq {m n : Nat} (A : Fin m → Fin n → α) :
    (fun c => f (gaussKernel R A c)) = gaussKernel S (fun i j => f (A i j)) := by
  funext c
  unfold gaussKernel
  have hB := hf.gjIter_eq A m
  have hpiv : ∀ col : Fin n,
      (findFirst fun r : Fin m => decide (firstNonzero R (gjIter R A m r) = col.val)) =
      (findFirst fun r : Fin m => decide (firstNonzero S (gjIter S (fun i j => f (A i j)) m r) = col.val)) :=
    fun col => findFirst_congr fun r => by rw [hf.firstNonzero_eq, ← hB]
  simp only [hpiv]
  split
  · dsimp only
    split
    · exact hf.map_one
    · split
      · simp only [hf.map_sub, hf.map_zero]; exact congrArg (S.sub S.zero) (congrFun (congrFun hB _) _)
      · exact hf.map_zero
  · exact hf.map_zero

include hf in
theorem polyLen_eq {M : Nat} (p : Fin M → α) :
    polyLen R p = polyLen S (fun i => f (p i)) := by
  unfold polyLen
  congr 1
  exact findFirst_congr fun i => by rw [hf.map_eq, hf.map_zero]

include hf in
theorem polyZero_eq (M : Nat) : (fun i => f (polyZero R M i)) = polyZero S M :=
  funext fun _ => hf.map_zero

include hf in
theorem polyOne_eq (M : Nat) : (fun i => f (polyOne R M i)) = polyOne S M :=
  funext fun i => by unfold polyOne; split <;> [exact hf.map_one; exact hf.map_zero]

include hf in
theorem polyX_eq (M : Nat) : (fun i => f (polyX R M i)) = polyX S M :=
  funext fun i => by unfold polyX; split <;> [exact hf.map_one; exact hf.map_zero]

include hf in
theorem polyAdd_eq {M : Nat} (p q : Fin M → α) :
    (fun i => f (polyAdd R p q i)) = polyAdd S (fun i => f (p i)) (fun i => f (q i)) :=
  funext fun _i => hf.map_add _ _

include hf in
theorem polyScale_eq {M : Nat} (c : α) (p : Fin M → α) :
    (fun i => f (polyScale R c p i)) = polyScale S (f c) (fun i => f (p i)) :=
  funext fun _i => hf.map_mul _ _

include hf in
theorem polyEval_eq {M : Nat} (p : Fin M → α) (x : α) :
    f (polyEval R p x) = polyEval S (fun i => f (p i)) (f x) := by
  unfold polyEval
  rw [show List.ofFn (fun i => f (p i)) = (List.ofFn p).map f from List.map_ofFn.symm,
    List.foldr_map]
  induction List.ofFn p with
  | nil => exact hf.map_zero
  | cons a l ih => simp only [List.foldr_cons, hf.map_add, hf.map_mul, ih]

include hf in
theorem polyMul_eq {M : Nat} (p q : Fin M → α) :
    (fun k => f (polyMul R p q k)) = polyMul S (fun i => f (p i)) (fun i => f (q i)) := by
  funext k; unfold polyMul; rw [hf.vecSum_eq]
  congr 1; funext i; split <;> [exact hf.map_mul _ _; exact hf.map_zero]

include hf in
theorem polyDivStep_eq {M : Nat} (b a : Fin M → α) :
    (fun i => f (polyDivStep R b a i)) = polyDivStep S (fun i => f (b i)) (fun i => f (a i)) := by
  funext i; unfold polyDivStep; dsimp only; simp only [hf.polyLen_eq]
  split
  · dsimp only; split <;> simp only [hf.map_sub, hf.map_mul, hf.map_inv]
  · rfl

include hf in
theorem polyModIter_eq {M : Nat} (b a : Fin M → α) (t : Nat) :
    (fun i => f (polyModIter R b a t i)) =
      polyModIter S (fun i => f (b i)) (fun i => f (a i)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [polyModIter, hf.polyDivStep_eq, ih]

include hf in
theorem polyMod_eq {M : Nat} (a b : Fin M → α) :
    (fun i => f (polyMod R a b i)) = polyMod S (fun i => f (a i)) (fun i => f (b i)) :=
  hf.polyModIter_eq b a M

include hf in
theorem polyGcd_eq {M : Nat} (a b : Fin M → α) :
    (fun i => f (polyGcd R a b i)) = polyGcd S (fun i => f (a i)) (fun i => f (b i)) := by
  have aux : ∀ t : Nat,
      (fun i => f ((polyGcdIter R (a, b) t).1 i)) =
        (polyGcdIter S (fun i => f (a i), fun i => f (b i)) t).1 ∧
      (fun i => f ((polyGcdIter R (a, b) t).2 i)) =
        (polyGcdIter S (fun i => f (a i), fun i => f (b i)) t).2 := by
    intro t; induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      simp only [polyGcdIter, polyGcdStep, hf.polyLen_eq ((polyGcdIter R (a, b) t).2), ih.2]
      split
      · exact ih
      · exact ⟨ih.2, by rw [hf.polyMod_eq, ih.1, ih.2]⟩
  exact (aux (M + 1)).1

include hf in
theorem polyFrobStep_eq {M : Nat} (g a : Fin M → α) :
    (fun i => f (polyFrobStep R g a i)) =
      polyFrobStep S (fun i => f (g i)) (fun i => f (a i)) := by
  funext i; unfold polyFrobStep
  have h1 := congrFun (hf.polyMod_eq (polyMul R a a)
    (fun j : Fin (2 * M) => if hj : j.val < M then g ⟨j.val, hj⟩ else R.zero)) ⟨i.val, by omega⟩
  rw [h1, hf.polyMul_eq]
  congr 2; funext j; split <;> [rfl; exact hf.map_zero]

include hf in
theorem polyFrobPow_eq {M : Nat} (g a : Fin M → α) (k : Nat) :
    (fun i => f (polyFrobPow R g a k i)) =
      polyFrobPow S (fun i => f (g i)) (fun i => f (a i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [polyFrobPow, hf.polyFrobStep_eq, ih]

include hf in
theorem polyTrace_eq {M : Nat} (h : Nat) (g : Fin M → α) (r : α) :
    (fun i => f (polyTrace R h g r i)) = polyTrace S h (fun i => f (g i)) (f r) := by
  have aux : ∀ (a : Fin M → α) (k : Nat),
      (fun i => f ((polyTraceIter R g a k).1 i)) =
        (polyTraceIter S (fun i => f (g i)) (fun i => f (a i)) k).1 ∧
      (fun i => f ((polyTraceIter R g a k).2 i)) =
        (polyTraceIter S (fun i => f (g i)) (fun i => f (a i)) k).2 := by
    intro a k; induction k with
    | zero => exact ⟨hf.polyZero_eq M, hf.polyMod_eq a g⟩
    | succ k ih =>
      simp only [polyTraceIter, hf.polyAdd_eq, hf.polyFrobStep_eq, ih.1, ih.2, and_self]
  unfold polyTrace
  rw [(aux _ h).1, hf.polyScale_eq, hf.polyX_eq]

include hf in
theorem czRoots_eq {M t : Nat} (h : Nat) (rs : Fin t → α) (g : Fin M → α) :
    (fun i => (czRoots R h rs g i).map f) = czRoots S h (fun k => f (rs k)) (fun i => f (g i)) := by
  have hround : ∀ (r : α) (st : Fin M → Option (Fin M → α)),
      (fun i => (czRound R h r st i).map fun p j => f (p j)) =
        czRound S h (f r) (fun i => (st i).map fun p j => f (p j)) := by
    intro r st
    unfold czRound
    rw [compactOpt_map']
    congr 1; funext idx; dsimp only
    cases hst : st ⟨idx.val / 2, by omega⟩ with
    | none => rfl
    | some p =>
      dsimp only [Option.map_some]
      have hrhs : (fun i => f ((if idx.val % 2 = 0 then polyTrace R h p r
          else polyAdd R (polyTrace R h p r) (polyOne R M)) i)) =
          (if idx.val % 2 = 0 then polyTrace S h (fun j => f (p j)) (f r)
          else polyAdd S (polyTrace S h (fun j => f (p j)) (f r)) (polyOne S M)) := by
        split <;> [exact hf.polyTrace_eq h p r; rw [hf.polyAdd_eq, hf.polyTrace_eq, hf.polyOne_eq]]
      have hgcd : (fun i => f (polyGcd R p (if idx.val % 2 = 0 then polyTrace R h p r
          else polyAdd R (polyTrace R h p r) (polyOne R M)) i)) =
          polyGcd S (fun j => f (p j)) (if idx.val % 2 = 0 then polyTrace S h (fun j => f (p j)) (f r)
          else polyAdd S (polyTrace S h (fun j => f (p j)) (f r)) (polyOne S M)) := by
        rw [hf.polyGcd_eq, hrhs]
      rw [hf.polyLen_eq (polyGcd R p _), hgcd]
      by_cases hlen : 2 ≤ polyLen S (polyGcd S (fun j => f (p j))
          (if idx.val % 2 = 0 then polyTrace S h (fun j => f (p j)) (f r)
          else polyAdd S (polyTrace S h (fun j => f (p j)) (f r)) (polyOne S M)))
      · simp only [hlen, ↓reduceIte, Option.map_some, hgcd]
      · simp only [hlen, ↓reduceIte, Option.map_none]
  have hiter : ∀ (init : Fin M → Option (Fin M → α)) (k : Nat),
      (fun i => (czIter R h rs init k i).map fun p j => f (p j)) =
        czIter S h (fun k => f (rs k)) (fun i => (init i).map fun p j => f (p j)) k := by
    intro init k; induction k with
    | zero => rfl
    | succ k ih =>
      funext i; unfold czIter; split
      · exact congrFun ((hround _ _).trans (congrArg _ ih)) i
      · exact congrFun ih i
  funext i; unfold czRoots; rw [hf.polyLen_eq]
  split
  · rfl
  · have hg : (fun j => f (polyGcd R g (polyAdd R (polyFrobPow R g (polyX R M) h) (polyX R M)) j)) =
        polyGcd S (fun j => f (g j)) (polyAdd S (polyFrobPow S (fun j => f (g j)) (polyX S M) h) (polyX S M)) := by
      rw [hf.polyGcd_eq, hf.polyAdd_eq, hf.polyFrobPow_eq, hf.polyX_eq]
    let initR : Fin M → Option (Fin M → α) := fun i =>
      if i.val = 0 ∧ 2 ≤ polyLen R (polyGcd R g (polyAdd R (polyFrobPow R g (polyX R M) h) (polyX R M)))
      then some (polyGcd R g (polyAdd R (polyFrobPow R g (polyX R M) h) (polyX R M))) else none
    have hinit : (fun i : Fin M => (initR i).map fun p j => f (p j)) =
        (fun i : Fin M => if i.val = 0 ∧ 2 ≤ polyLen S
          (polyGcd S (fun j => f (g j)) (polyAdd S (polyFrobPow S (fun j => f (g j)) (polyX S M) h) (polyX S M)))
          then some (polyGcd S (fun j => f (g j)) (polyAdd S (polyFrobPow S (fun j => f (g j)) (polyX S M) h) (polyX S M)))
          else none) := by
      funext j; dsimp only [initR]; rw [hf.polyLen_eq (polyGcd R g _), hg]; split <;> simp [hg]
    have hi := congrFun (hiter initR t) i
    rw [hinit] at hi
    dsimp only
    change Option.map f (match czIter R h rs initR t i with | none => none | some p => _) = _
    rw [← hi]
    cases hci : czIter R h rs initR t i with
    | none => rfl
    | some p =>
      dsimp only [Option.map_some]
      by_cases hdeg : polyLen R p = 2
      · have hdeg' : (polyLen S fun j => f (p j)) = 2 := (hf.polyLen_eq p).symm.trans hdeg
        simp only [dite_eq_left hdeg, dite_eq_left hdeg', Option.map_some, hf.map_sub, hf.map_zero,
          hf.map_mul, hf.map_inv]
      · have hdeg' : (polyLen S fun j => f (p j)) ≠ 2 := fun e => hdeg ((hf.polyLen_eq p).trans e)
        simp only [dite_eq_right hdeg, dite_eq_right hdeg', Option.map_none]

include hf in
theorem bivarShift_eq {K L : Nat} (P : Bivar α K L) (b : α) :
    (fun i k => f (bivarShift R P b i k)) = bivarShift S (fun i k => f (P i k)) (f b) := by
  have aux : ∀ s, (fun i k => f (bivarShiftIter R P b s i k)) =
      bivarShiftIter S (fun i k => f (P i k)) (f b) s := by
    intro s; induction s with
    | zero => funext i k; exact hf.map_zero
    | succ s ih =>
      funext i k; unfold bivarShiftIter bivarHornerStep
      simp only [hf.map_add, hf.map_mul]
      rw [show (f (if hj : L - 1 - s < L ∧ k.val = 0 then P i ⟨L - 1 - s, hj.1⟩ else R.zero)) =
          (if hj : L - 1 - s < L ∧ k.val = 0 then f (P i ⟨L - 1 - s, hj.1⟩) else S.zero) by
            split <;> [rfl; exact hf.map_zero],
        show f (bivarShiftIter R P b s i k) = _ from congrFun (congrFun ih i) k,
        show (f (if hs : 1 ≤ i.val ∧ 1 ≤ k.val then
            bivarShiftIter R P b s ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ else R.zero)) =
          (if hs : 1 ≤ i.val ∧ 1 ≤ k.val then
            bivarShiftIter S (fun i k => f (P i k)) (f b) s ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
            else S.zero) by
            split <;> [exact congrFun (congrFun ih _) _; exact hf.map_zero]]
  exact aux L

include hf in
theorem bivarMinT_eq {K L : Nat} (P : Bivar α K L) :
    bivarMinT R P = bivarMinT S (fun i k => f (P i k)) :=
  findFirst_congr fun i => by rw [hf.firstNonzero_eq]

include hf in
theorem bivarStripT_eq {K L : Nat} (P : Bivar α K L) :
    (fun i k => f (bivarStripT R P i k)) = bivarStripT S (fun i k => f (P i k)) := by
  funext i k; unfold bivarStripT; rw [hf.bivarMinT_eq]
  split <;> [rfl; exact hf.map_zero]

include hf in
theorem bivarConstT_eq {K L : Nat} (P : Bivar α K L) :
    (fun k => f (bivarConstT R P k)) = bivarConstT S (fun i k => f (P i k)) := by
  funext k; unfold bivarConstT; split <;> [rfl; exact hf.map_zero]

include hf in
theorem bivarEvalY_eq {K L : Nat} (P : Bivar α K L) (b : α) :
    (fun i => f (bivarEvalY R P b i)) = bivarEvalY S (fun i k => f (P i k)) (f b) :=
  funext fun i => hf.polyEval_eq (P i) b

include hf in
theorem sudanExtract_eq {D K L cap t : Nat} (h : Nat) (rs : Fin t → α) (P : Bivar α K L) :
    (fun i => (sudanExtract R (D := D) (K := K) (L := L) (cap := cap) h rs P i).map fun p j => f (p j)) =
      sudanExtract S h (fun k => f (rs k)) (fun i k => f (P i k)) := by
  let mapNode (nd : SudanNode α D K L) : SudanNode β D K L :=
    (fun j => f (nd.1 j), fun i k => f (nd.2 i k))
  have hset : ∀ (v : Fin (D + 1) → α) (d : Nat) (b : α),
      (fun j => f (setCoeff v d b j)) = setCoeff (fun j => f (v j)) d (f b) := by
    intro v d b; funext j; unfold setCoeff; split <;> rfl
  have hstep : ∀ (d : Nat) (nodes : Fin cap → Option (SudanNode α D K L)),
      (fun i => (sudanStep R h rs d nodes i).map mapNode) =
        sudanStep S h (fun k => f (rs k)) d (fun i => (nodes i).map mapNode) := by
    intro d nodes; unfold sudanStep; rw [compactOpt_map']; congr 1; funext idx; dsimp only
    cases hnd : nodes _ with
    | none => rfl
    | some nd =>
      dsimp only [Option.map_some, mapNode]
      have hv_lt : idx.val % L < L := by
        have := idx.isLt
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by simp [hz] at this)
      have hcz := congrFun (hf.czRoots_eq h rs (bivarConstT R nd.2)) ⟨idx.val % L, hv_lt⟩
      rw [hf.bivarConstT_eq] at hcz; rw [← hcz]
      cases hrb : czRoots R h rs (bivarConstT R nd.2) _ with
      | none => rfl
      | some b =>
        dsimp only [Option.map_some]
        have hP' : (fun i k => f (bivarStripT R (bivarShift R nd.2 b) i k)) =
            bivarStripT S (bivarShift S (fun i k => f (nd.2 i k)) (f b)) := by
          rw [hf.bivarStripT_eq, hf.bivarShift_eq]
        rw [hf.bivarMinT_eq (bivarStripT R _), hf.polyLen_eq (bivarConstT R _),
          hf.bivarConstT_eq, hP']
        split <;> simp only [Option.map_some, Option.map_none, hset, hP']
  have hiter : ∀ (init : Fin cap → Option (SudanNode α D K L)) (s : Nat),
      (fun i => (sudanIter R h rs init s i).map mapNode) =
        sudanIter S h (fun k => f (rs k)) (fun i => (init i).map mapNode) s := by
    intro init s; induction s with
    | zero => rfl
    | succ s ih => simp only [sudanIter, hstep, ih]
  unfold sudanExtract
  rw [compactOpt_map']; congr 1; funext idx
  have hP0 := hf.bivarStripT_eq P
  let initR : Fin cap → Option (SudanNode α D K L) := fun i =>
    if i.val = 0 ∧ bivarMinT R (bivarStripT R P) < K ∧
      2 ≤ polyLen R (bivarConstT R (bivarStripT R P)) then some (fun _ => R.zero, bivarStripT R P)
    else none
  have hinit : (fun i : Fin cap => (initR i).map mapNode) =
      (fun i : Fin cap => if i.val = 0 ∧ bivarMinT S (bivarStripT S (fun a b => f (P a b))) < K ∧
        2 ≤ polyLen S (bivarConstT S (bivarStripT S (fun a b => f (P a b))))
        then some (fun _ => S.zero, bivarStripT S (fun a b => f (P a b))) else none) := by
    funext i; dsimp only [initR]
    rw [hf.bivarMinT_eq (bivarStripT R P), hf.polyLen_eq (bivarConstT R _),
      hf.bivarConstT_eq, hP0]
    split
    · simp only [Option.map_some, mapNode, hf.map_zero, hP0]
    · rfl
  have hL_pos : ∀ (idx : Fin (cap * L)), idx.val / L < cap := fun idx => by
    have := idx.isLt
    have hL : 0 < L := Nat.pos_of_ne_zero fun hz => by simp [hz] at this
    exact (Nat.div_lt_iff_lt_mul hL).mpr this
  have hL_mod : ∀ (idx : Fin (cap * L)), idx.val % L < L := fun idx => by
    have := idx.isLt
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by simp [hz] at this)
  have hl := congrFun (hiter initR D) ⟨idx.val / L, hL_pos idx⟩
  rw [hinit] at hl
  dsimp only
  change (match sudanIter R h rs initR D ⟨idx.val / L, hL_pos idx⟩ with
      | none => none
      | some node => match czRoots R h rs (bivarConstT R node.2) ⟨idx.val % L, hL_mod idx⟩ with
        | none => none
        | some b => if polyLen R (bivarEvalY R node.2 b) = 0 then some (setCoeff node.1 D b) else none).map _ = _
  rw [← hl]
  cases hnd : sudanIter R h rs initR D ⟨idx.val / L, hL_pos idx⟩ with
  | none => rfl
  | some nd =>
    dsimp only [Option.map_some, mapNode]
    have hcz := congrFun (hf.czRoots_eq h rs (bivarConstT R nd.2)) ⟨idx.val % L, hL_mod idx⟩
    rw [hf.bivarConstT_eq] at hcz; rw [← hcz]
    cases hrb : czRoots R h rs (bivarConstT R nd.2) _ with
    | none => rfl
    | some b =>
      dsimp only [Option.map_some]
      rw [hf.polyLen_eq (bivarEvalY R nd.2 b), hf.bivarEvalY_eq]
      split <;> simp only [Option.map_some, Option.map_none, hset]

include hf in
theorem sudanDecode_eq (D W m t h : Nat) (rs : Fin t → α) (samples : Fin m → Option (α × α)) :
    (fun i => (sudanDecode R D W m t h rs samples i).map fun p j => f (p j)) =
      sudanDecode S D W m t h (fun k => f (rs k))
        (fun r => (samples r).map fun pt => (f pt.1, f pt.2)) := by
  unfold sudanDecode
  rw [hf.sudanExtract_eq]
  congr 1
  have hu : ∀ (v : Fin (weightedMonomialList D W).length → α),
      (fun i k => f (unpackBivar R D W v i k)) = unpackBivar S D W (fun c => f (v c)) := by
    intro v; funext i k; unfold unpackBivar; dsimp only; split <;> [rfl; exact hf.map_zero]
  rw [hu, hf.gaussKernel_eq]
  congr 2; funext r c; unfold interpMatrix; dsimp only
  cases hs : samples r with
  | none => exact hf.map_zero
  | some pt => simp only [Option.map_some, hf.map_mul, hf.ringPow_eq]

include hf in
theorem filterUniqueRoot_eq {D cap : Nat} (cands : Fin cap → Option (Fin (D + 1) → α)) (t₀ z : α) :
    (filterUniqueRoot R cands t₀ z).map f =
      filterUniqueRoot S (fun i => (cands i).map fun p j => f (p j)) (f t₀) (f z) := by
  let mp : (Fin (D + 1) → α) → (Fin (D + 1) → β) := fun p j => f (p j)
  let mR : Fin cap → Option (Fin (D + 1) → α) := fun i =>
    match cands i with
    | none => none
    | some p => if R.eq (polyEval R p t₀) z then some p else none
  let mS : Fin cap → Option (Fin (D + 1) → β) := fun i =>
    match (cands i).map mp with
    | none => none
    | some p => if S.eq (polyEval S p (f t₀)) (f z) then some p else none
  have hmatch : ∀ i, (mR i).map mp = mS i := by
    intro i; dsimp only [mR, mS]
    cases hci : cands i with
    | none => rfl
    | some p =>
      dsimp only [Option.map_some, mp]
      rw [hf.map_eq, hf.polyEval_eq]
      split <;> rfl
  let uR : Fin cap → Option (Fin (D + 1) → α) := fun i =>
    match mR i with
    | none => none
    | some p =>
      if (findFirst fun j : Fin cap =>
        if j.val < i.val then
          match mR j with
          | none => false
          | some q => (List.finRange (D + 1)).all fun d => R.eq (p d) (q d)
        else false) = cap then some p else none
  let uS : Fin cap → Option (Fin (D + 1) → β) := fun i =>
    match mS i with
    | none => none
    | some p =>
      if (findFirst fun j : Fin cap =>
        if j.val < i.val then
          match mS j with
          | none => false
          | some q => (List.finRange (D + 1)).all fun d => S.eq (p d) (q d)
        else false) = cap then some p else none
  have huniq : (fun i => (uR i).map mp) = uS := by
    funext i; dsimp only [uR, uS]; rw [← hmatch i]
    cases hmi : mR i with
    | none => rfl
    | some p =>
      dsimp only [Option.map_some]
      have hdup : (findFirst fun j : Fin cap =>
          if j.val < i.val then
            match mR j with
            | none => false
            | some q => (List.finRange (D + 1)).all fun d => R.eq (p d) (q d)
          else false) =
          (findFirst fun j : Fin cap =>
          if j.val < i.val then
            match mS j with
            | none => false
            | some q => (List.finRange (D + 1)).all fun d => S.eq (mp p d) (q d)
          else false) := by
        refine findFirst_congr fun j => ?_
        split
        · rw [← hmatch j]
          cases hmj : mR j with
          | none => rfl
          | some q =>
            dsimp only [Option.map_some, mp]
            congr 1; funext d; exact hf.map_eq _ _
        · rfl
      rw [hdup]
      split <;> rfl
  have hc0 := congrFun ((compactOpt_map' (k := 2) mp uR).trans (congrArg (compactOpt 2) huniq)) ⟨0, by omega⟩
  have hc1 := congrFun ((compactOpt_map' (k := 2) mp uR).trans (congrArg (compactOpt 2) huniq)) ⟨1, by omega⟩
  change Option.map f (match compactOpt 2 uR ⟨0, by omega⟩, compactOpt 2 uR ⟨1, by omega⟩ with
      | some p, none => some (p ⟨0, Nat.succ_pos D⟩) | _, _ => none) =
    match compactOpt 2 uS ⟨0, by omega⟩, compactOpt 2 uS ⟨1, by omega⟩ with
      | some p, none => some (p ⟨0, Nat.succ_pos D⟩) | _, _ => none
  rw [← hc0, ← hc1]
  cases compactOpt 2 uR ⟨0, by omega⟩ <;> cases compactOpt 2 uR ⟨1, by omega⟩ <;> rfl

end RingOps.Hom

/-! ### Gauss–Jordan correctness over an arbitrary field -/

section FieldGauss

variable {F : Type} [Field F] [DecidableEq F]

theorem vecSum_ofField {n : Nat} (v : Fin n → F) :
    vecSum (RingOps.ofField F) v = ∑ i : Fin n, v i := by
  unfold vecSum RingOps.ofField
  rw [← List.sum_eq_foldr, List.sum_ofFn]

theorem ringPow_ofField (x : F) (k : Nat) :
    ringPow (RingOps.ofField F) x k = x ^ k := by
  induction k with
  | zero => simp [ringPow, RingOps.ofField]
  | succ k ih => rw [ringPow, ih]; change x * x ^ k = _; exact (pow_succ' x k).symm

/-- Reduced-row-echelon invariant on the first `t` rows of `A`. -/
private def GJInv {m n : Nat} (t : Nat) (A : Fin m → Fin n → F) : Prop :=
  ∀ r : Fin m, r.val < t →
    let p := firstNonzero (RingOps.ofField F) (A r)
    ∀ hp : p < n, A r ⟨p, hp⟩ = 1 ∧ ∀ i : Fin m, i ≠ r → A i ⟨p, hp⟩ = 0

private theorem firstNonzero_ofField_lt {n : Nat} (row : Fin n → F) (h : firstNonzero (RingOps.ofField F) row < n) :
    row ⟨firstNonzero (RingOps.ofField F) row, h⟩ ≠ 0 := by
  have hs := findFirst_spec (fun c => !((RingOps.ofField F).eq (row c) (RingOps.ofField F).zero)) h
  simpa only [firstNonzero, RingOps.ofField, Bool.not_eq_true', decide_eq_false_iff_not] using hs

private theorem firstNonzero_ofField_before {n : Nat} (row : Fin n → F) (j : Fin n)
    (hj : j.val < firstNonzero (RingOps.ofField F) row) : row j = 0 := by
  have hb := findFirst_before (fun c => !((RingOps.ofField F).eq (row c) (RingOps.ofField F).zero)) j hj
  simpa only [firstNonzero, RingOps.ofField, Bool.not_eq_false', decide_eq_true_eq] using hb

private theorem gjStep_ker {m n : Nat} (r : Nat) (A : Fin m → Fin n → F) (v : Fin n → F) :
    (∀ i, ∑ j, gjStep (RingOps.ofField F) r A i j * v j = 0) ↔
    (∀ i, ∑ j, A i j * v j = 0) := by
  unfold gjStep; dsimp only
  split
  · rename_i hr
    set p := firstNonzero (RingOps.ofField F) (A ⟨r, hr⟩)
    split
    · rename_i hp
      dsimp only
      have hne : A ⟨r, hr⟩ ⟨p, hp⟩ ≠ 0 := firstNonzero_ofField_lt _ hp
      constructor
      · intro hB i
        have hrow : ∑ j, A ⟨r, hr⟩ j * v j = 0 := by
          have hrB := hB ⟨r, hr⟩
          simp only [↓reduceIte, RingOps.ofField, mul_assoc, ← Finset.mul_sum] at hrB
          exact (mul_eq_zero.mp hrB).resolve_left (inv_ne_zero hne)
        by_cases hir : i.val = r
        · exact (show i = ⟨r, hr⟩ from Fin.ext hir) ▸ hrow
        · have hiB := hB i
          simp only [hir, ↓reduceIte, RingOps.ofField, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum, hrow, mul_zero, sub_zero] at hiB
          exact hiB
      · intro hA i
        by_cases hir : i.val = r
        · simp only [hir, ↓reduceIte, RingOps.ofField, mul_assoc, ← Finset.mul_sum, hA ⟨r, hr⟩, mul_zero]
        · simp only [hir, ↓reduceIte, RingOps.ofField, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum, hA i, hA ⟨r, hr⟩, mul_zero, sub_zero]
    · exact Iff.rfl
  · exact Iff.rfl

private theorem gjStep_inv {m n : Nat} (t : Nat) (A : Fin m → Fin n → F) (hinv : GJInv t A) :
    GJInv (t + 1) (gjStep (RingOps.ofField F) t A) := by
  unfold gjStep; dsimp only
  split
  · rename_i ht
    set p := firstNonzero (RingOps.ofField F) (A ⟨t, ht⟩)
    split
    · rename_i hp
      have hne : A ⟨t, ht⟩ ⟨p, hp⟩ ≠ 0 := firstNonzero_ofField_lt _ hp
      have hnot_eq : ∀ r : Fin m, r.val < t → firstNonzero (RingOps.ofField F) (A r) ≠ p := by
        intro r hrt he
        have hz := (hinv r hrt (he ▸ hp)).2 ⟨t, ht⟩ (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        exact hne (by convert hz using 2; exact Fin.ext he.symm)
      have hsame_before : ∀ r : Fin m, r.val < t →
          ∀ j : Fin n, j.val < firstNonzero (RingOps.ofField F) (A r) →
            (if r.val = t then (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j
             else A r j - A r ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j) = 0 := by
        intro r hrt j hj
        have hrt' : r.val ≠ t := by omega
        simp only [hrt', ↓reduceIte]
        have h1 : A r j = 0 := firstNonzero_ofField_before (A r) j hj
        by_cases hjp : j.val < p
        · rw [h1, firstNonzero_ofField_before (A ⟨t, ht⟩) j hjp]; ring
        · by_cases heq : j.val = p
          · rw [show j = ⟨p, hp⟩ from Fin.ext heq] at h1 ⊢; rw [h1]; ring
          · have hlt : p < j.val := by omega
            have hle : p < firstNonzero (RingOps.ofField F) (A r) := lt_trans hlt hj
            have hArp : A r ⟨p, hp⟩ = 0 := firstNonzero_ofField_before (A r) ⟨p, hp⟩ hle
            rw [h1, hArp]; ring
      intro r hr _ hpr
      by_cases hrt : r.val = t
      · have hfn : firstNonzero (RingOps.ofField F)
            (fun j => if r.val = t then (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j
             else A r j - A r ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j) = p := by
          refine (findFirst_eq_iff _ ⟨p, hp⟩).mpr ⟨?_, fun j hj => ?_⟩
          · simp only [RingOps.ofField, hrt, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
            exact mul_ne_zero (inv_ne_zero hne) hne
          · simp only [RingOps.ofField, hrt, ↓reduceIte, Bool.not_eq_false', decide_eq_true_eq]
            rw [firstNonzero_ofField_before (A ⟨t, ht⟩) j hj, mul_zero]
        have hfn' : firstNonzero (RingOps.ofField F)
            (fun j => if r.val = t then (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j
             else A r j - A r ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j) = p := hfn
        rw [show (⟨_, hpr⟩ : Fin n) = ⟨p, hp⟩ from Fin.ext hfn']
        refine ⟨?_, fun i hi => ?_⟩
        · simp only [RingOps.ofField, hrt, ↓reduceIte, inv_mul_cancel₀ hne]
        · have hit : i.val ≠ t := fun e => hi (Fin.ext (e.trans hrt.symm))
          simp only [RingOps.ofField, hit, ↓reduceIte]
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, sub_self]
      · have hrt' : r.val < t := by omega
        have hpr_old : firstNonzero (RingOps.ofField F) (A r) < n := by
          by_contra hge
          have hall : ∀ j : Fin n, A r j = 0 := fun j =>
            firstNonzero_ofField_before (A r) j (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hge))
          have hall' := findFirst_spec _ hpr
          have hzero : (if r.val = t then (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ ⟨_, hpr⟩
              else A r ⟨_, hpr⟩ - A r ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ ⟨_, hpr⟩) = (0 : F) :=
            hsame_before r hrt' ⟨_, hpr⟩ (lt_of_lt_of_le hpr (Nat.le_of_not_lt hge))
          change (!decide ((if r.val = t then (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ ⟨_, hpr⟩
              else A r ⟨_, hpr⟩ - A r ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ ⟨_, hpr⟩) = 0)) = true at hall'
          simp [hzero] at hall'
        have hAtq : A ⟨t, ht⟩ ⟨firstNonzero (RingOps.ofField F) (A r), hpr_old⟩ = 0 :=
          (hinv r hrt' hpr_old).2 ⟨t, ht⟩ (fun h => hrt (congrArg Fin.val h).symm)
        have hArq : A r ⟨firstNonzero (RingOps.ofField F) (A r), hpr_old⟩ = 1 :=
          (hinv r hrt' hpr_old).1
        have hfn : firstNonzero (RingOps.ofField F)
            (fun j => if r.val = t then (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j
             else A r j - A r ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ j) =
            firstNonzero (RingOps.ofField F) (A r) := by
          refine (findFirst_eq_iff _ ⟨_, hpr_old⟩).mpr ⟨?_, fun j hj => ?_⟩
          · dsimp only; rw [ite_eq_right hrt, hAtq, mul_zero, sub_zero, hArq]; simp [RingOps.ofField]
          · simp only [RingOps.ofField, Bool.not_eq_false', decide_eq_true_eq]
            exact hsame_before r hrt' j hj
        rw [show (⟨_, hpr⟩ : Fin n) = ⟨_, hpr_old⟩ from Fin.ext hfn]
        refine ⟨by change (if r.val = t then _ else A r _ - A r ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ _) = 1
                   rw [ite_eq_right hrt, hAtq, mul_zero, sub_zero, hArq],
          fun i hi => ?_⟩
        by_cases hit : i.val = t
        · change (if i.val = t then (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ _ else _) = 0
          rw [ite_eq_left hit, hAtq, mul_zero]
        · change (if i.val = t then _ else A i _ - A i ⟨p, hp⟩ * (A ⟨t, ht⟩ ⟨p, hp⟩)⁻¹ * A ⟨t, ht⟩ _) = 0
          rw [ite_eq_right hit, hAtq, mul_zero, sub_zero]
          exact (hinv r hrt' hpr_old).2 i hi
    · rename_i hp; intro r hr q hpr
      by_cases hrt : r.val = t
      · exfalso; dsimp only [q] at hpr; rw [show r = ⟨t, ht⟩ from Fin.ext hrt] at hpr; exact hp hpr
      · exact hinv r (by omega) hpr
  · intro r hr _ hpr
    exact hinv r (by omega) hpr

/-- Gauss–Jordan produces a nonzero kernel vector whenever `m < n`. -/
theorem gaussKernel_spec {m n : Nat} (hmn : m < n) (A : Fin m → Fin n → F) :
    (∃ c : Fin n, gaussKernel (RingOps.ofField F) A c ≠ 0) ∧
    ∀ i : Fin m, ∑ j : Fin n, A i j * gaussKernel (RingOps.ofField F) A j = 0 := by
  let B := gjIter (RingOps.ofField F) A m
  have hinv : GJInv m B := by
    have aux : ∀ t, GJInv t (gjIter (RingOps.ofField F) A t) := fun t => by
      induction t with
      | zero => intro r hr; omega
      | succ t ih => exact gjStep_inv t _ ih
    exact aux m
  have hker : ∀ v : Fin n → F, (∀ i, ∑ j, B i j * v j = 0) ↔ (∀ i, ∑ j, A i j * v j = 0) := by
    intro v
    have aux : ∀ t, (∀ i, ∑ j, gjIter (RingOps.ofField F) A t i j * v j = 0) ↔
        (∀ i, ∑ j, A i j * v j = 0) := fun t => by
      induction t with
      | zero => exact Iff.rfl
      | succ t ih => exact (gjStep_ker t _ v).trans ih
    exact aux m
  let pivRow (c : Fin n) : Nat :=
    findFirst fun r : Fin m => decide (firstNonzero (RingOps.ofField F) (B r) = c.val)
  have hfree : ∃ c : Fin n, pivRow c = m := by
    by_contra hall
    push Not at hall
    let g : Fin n → Fin m := fun c =>
      ⟨pivRow c, lt_of_le_of_ne (findFirst_le _) (hall c)⟩
    have hginj : Function.Injective g := by
      intro c₁ c₂ he
      have h1 : firstNonzero (RingOps.ofField F) (B (g c₁)) = c₁.val :=
        of_decide_eq_true (findFirst_spec _ (g c₁).isLt)
      have h2 : firstNonzero (RingOps.ofField F) (B (g c₂)) = c₂.val :=
        of_decide_eq_true (findFirst_spec _ (g c₂).isLt)
      exact Fin.ext (h1.symm.trans ((congrArg (fun r => firstNonzero (RingOps.ofField F) (B r)) he).trans h2))
    have hle := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hle
    omega
  set freeCol := findFirst fun c : Fin n => decide (pivRow c = m)
  have hf : freeCol < n := (findFirst_lt_iff _).mpr (by obtain ⟨c, hc⟩ := hfree; exact ⟨c, decide_eq_true hc⟩)
  have hf_eq : pivRow ⟨freeCol, hf⟩ = m := of_decide_eq_true (findFirst_spec _ hf)
  have hv_def : gaussKernel (RingOps.ofField F) A = fun c =>
      if c.val = freeCol then 1
      else if hr : pivRow c < m then -B ⟨pivRow c, hr⟩ ⟨freeCol, hf⟩ else 0 := by
    funext c
    unfold gaussKernel; dsimp only
    rw [dite_eq_left hf]
    change (if c.val = freeCol then 1 else if hr : pivRow c < m then 0 - B ⟨pivRow c, hr⟩ ⟨freeCol, hf⟩ else 0) = _
    simp only [zero_sub]
  refine ⟨⟨⟨freeCol, hf⟩, by rw [hv_def]; simp⟩, (hker _).mp fun i => ?_⟩
  by_cases hpi : firstNonzero (RingOps.ofField F) (B i) < n
  · set pi : Fin n := ⟨firstNonzero (RingOps.ofField F) (B i), hpi⟩
    have hpi_ne_f : pi ≠ ⟨freeCol, hf⟩ := by
      intro he
      have hlt : pivRow pi < m := (findFirst_lt_iff _).mpr ⟨i, decide_eq_true rfl⟩
      rw [he, hf_eq] at hlt; omega
    have hpi_row : pivRow pi = i.val := by
      have hlt : pivRow pi < m := (findFirst_lt_iff _).mpr ⟨i, decide_eq_true rfl⟩
      have hs : firstNonzero (RingOps.ofField F) (B ⟨pivRow pi, hlt⟩) = pi.val :=
        of_decide_eq_true (findFirst_spec _ hlt)
      by_contra hne
      have h0 := (hinv i i.isLt hpi).2 ⟨pivRow pi, hlt⟩ (fun e => hne (congrArg Fin.val e))
      have h1 := firstNonzero_ofField_lt (B ⟨pivRow pi, hlt⟩) (hs ▸ hpi)
      exact h1 (by convert h0 using 2; exact Fin.ext hs)
    rw [hv_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ pi)]
    have hmemf : ⟨freeCol, hf⟩ ∈ Finset.univ.erase pi :=
      Finset.mem_erase.mpr ⟨hpi_ne_f.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmemf]
    have hrest : ∑ x ∈ (Finset.univ.erase pi).erase ⟨freeCol, hf⟩,
        B i x * (if x.val = freeCol then 1
          else if hr : pivRow x < m then -B ⟨pivRow x, hr⟩ ⟨freeCol, hf⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_erase] at hx
      have hxf : x.val ≠ freeCol := fun e => hx.1 (Fin.ext e)
      simp only [hxf, ↓reduceIte]
      split
      · rename_i hrx
        have hxs : firstNonzero (RingOps.ofField F) (B ⟨pivRow x, hrx⟩) = x.val :=
          of_decide_eq_true (findFirst_spec _ hrx)
        have hxi : i ≠ ⟨pivRow x, hrx⟩ := fun e => hx.2.1 (Fin.ext (by rw [← hxs, ← e]))
        have hBix := (hinv ⟨pivRow x, hrx⟩ hrx (hxs ▸ x.isLt)).2 i hxi
        have : B i x = 0 := by convert hBix using 2; exact Fin.ext hxs.symm
        rw [this, zero_mul]
      · exact mul_zero _
    rw [hrest, add_zero]
    have hpi_ne : pi.val ≠ freeCol := fun e => hpi_ne_f (Fin.ext e)
    have hpi_lt : pivRow pi < m := hpi_row ▸ i.isLt
    have hBipi : B i pi = 1 := (hinv i i.isLt hpi).1
    simp only [hpi_ne, ↓reduceIte, dite_eq_left hpi_lt, hBipi, one_mul, mul_one]
    rw [show (⟨pivRow pi, hpi_lt⟩ : Fin m) = i from Fin.ext hpi_row, neg_add_cancel]
  · apply Finset.sum_eq_zero; intro j _
    rw [firstNonzero_ofField_before (B i) j (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hpi)), zero_mul]

end FieldGauss

/-! ### Weighted monomials & interpolation -/

theorem weightedMonomialList_nodup (D W : Nat) : (weightedMonomialList D W).Nodup := by
  unfold weightedMonomialList
  apply List.Nodup.map
  · intro a b h
    simp only [Prod.mk.injEq] at h
    have hpos : 0 < W / D + 1 := Nat.succ_pos _
    exact Fin.ext (by rw [← Nat.div_add_mod a.val (W / D + 1), ← Nat.div_add_mod b.val (W / D + 1), h.1, h.2])
  · exact (List.nodup_finRange _).filter _

theorem mem_weightedMonomialList (D W i j : Nat) (hD : 0 < D) :
    (i, j) ∈ weightedMonomialList D W ↔ i + D * j ≤ W := by
  unfold weightedMonomialList isWeightedMonomial
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨idx, hle, he⟩
    simp only [Prod.mk.injEq] at he
    rwa [← he.1, ← he.2]
  · intro hle
    have hi : i < W + 1 := by omega
    have hj : j < W / D + 1 := by
      have : j ≤ W / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; omega)
      omega
    let L := W / D + 1
    have hidx : i * L + j < (W + 1) * L := by
      have h1 : i * L + j < (i + 1) * L := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right L hi)
    refine ⟨⟨i * L + j, hidx⟩, ?_, ?_⟩
    · have hd : (i * L + j) / L = i := by rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hj, Nat.add_zero]
      have hm : (i * L + j) % L = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rwa [hd, hm]
    · have hd : (i * L + j) / L = i := by rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hj, Nat.add_zero]
      have hm : (i * L + j) % L = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      exact Prod.ext hd hm

/-- Lower bound `W ^ 2 ≤ 2 * D * (weightedMonomialList D W).length` for `D ≥ 1`. -/
theorem weightedMonomialList_card_ge (D W : Nat) (hD : 0 < D) :
    W ^ 2 ≤ 2 * D * (weightedMonomialList D W).length := by
  set k := W / D
  have hW : W ≤ (k + 1) * D := by
    have h1 := Nat.div_add_mod W D
    have h2 := Nat.mod_lt W hD
    have h3 : (k + 1) * D = D * (W / D) + D := by simp only [k]; ring
    omega
  let emb : (_ : Nat) × Nat ↪ Nat × Nat :=
    ⟨fun p => (p.2, p.1), fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by
      simp only [Prod.mk.injEq] at h; simp [h]⟩
  let S : Finset (Nat × Nat) :=
    ((Finset.range (k + 1)).sigma (fun j => Finset.range (W + 1 - D * j))).map emb
  have hsub : S ⊆ (weightedMonomialList D W).toFinset := by
    intro p hp
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨⟨j, i⟩, ⟨hj, hi⟩, rfl⟩ := hp
    dsimp only at hj hi
    change (i, j) ∈ (weightedMonomialList D W).toFinset
    rw [List.mem_toFinset, mem_weightedMonomialList D W i j hD]
    have hDj : D * j ≤ W := by
      have h1 : j ≤ k := by omega
      have h2 := (Nat.le_div_iff_mul_le hD).mp h1
      rwa [mul_comm] at h2
    omega
  have hcard : S.card ≤ (weightedMonomialList D W).length := by
    calc S.card ≤ (weightedMonomialList D W).toFinset.card := Finset.card_le_card hsub
      _ = (weightedMonomialList D W).length := List.toFinset_card_of_nodup (weightedMonomialList_nodup D W)
  have hScard : 2 * S.card = ∑ j ∈ Finset.range (k + 1), 2 * (W + 1 - D * j) := by
    simp only [S, Finset.card_map, Finset.card_sigma, Finset.card_range, Finset.mul_sum]
  have hDk : D * k ≤ W := by
    have h1 := Nat.div_add_mod W D
    change D * (W / D) ≤ W; omega
  have hsum : (k + 1) * (2 * W + 2 - D * k) ≤ 2 * S.card := by
    have haux : ∀ m : Nat, D * m ≤ W + 1 →
        (m + 1) * (2 * (W + 1) - D * m) ≤ ∑ j ∈ Finset.range (m + 1), 2 * (W + 1 - D * j) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have hm' : D * m ≤ W + 1 := by nlinarith
        have h1 := ih hm'
        zify [hm, hm', show D * (m + 1) ≤ 2 * (W + 1) by omega, show D * m ≤ 2 * (W + 1) by omega] at h1 ⊢
        nlinarith
    exact (haux k (Nat.le_succ_of_le hDk)).trans hScard.symm.le
  have h2 : (k + 1) * W ≤ (k + 1) * (2 * W + 2 - D * k) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : W * W ≤ D * ((k + 1) * W) := by
    rw [show D * ((k + 1) * W) = ((k + 1) * D) * W by ring]
    exact Nat.mul_le_mul_right W hW
  nlinarith

theorem unpackBivar_weighted {F : Type} [Field F] [DecidableEq F] {D W : Nat} (hD : 0 < D)
    (v : Fin (weightedMonomialList D W).length → F) :
    WeightedSupported D W (unpackBivar (RingOps.ofField F) D W v) := by
  intro i j hne
  unfold unpackBivar at hne; dsimp only at hne
  split at hne
  · rename_i hu
    have hs := of_decide_eq_true (findFirst_spec _ hu)
    have hmem : (i.val, j.val) ∈ weightedMonomialList D W := hs ▸ List.getElem_mem hu
    exact (mem_weightedMonomialList D W i.val j.val hD).mp hmem
  · exact (hne rfl).elim

theorem unpackBivar_at_monomial {F : Type} [Field F] [DecidableEq F] {D W : Nat}
    (v : Fin (weightedMonomialList D W).length → F)
    (c : Fin (weightedMonomialList D W).length)
    (i : Fin (W + 1)) (j : Fin (W / D + 1))
    (h : (weightedMonomialList D W)[c.val] = (i.val, j.val)) :
    unpackBivar (RingOps.ofField F) D W v i j = v c := by
  unfold unpackBivar
  have hlt : findFirst (fun u : Fin (weightedMonomialList D W).length =>
      decide ((weightedMonomialList D W)[u.val] = (i.val, j.val))) < (weightedMonomialList D W).length :=
    (findFirst_lt_iff _).mpr ⟨c, decide_eq_true h⟩
  dsimp only; rw [dite_eq_left hlt]
  have hs := of_decide_eq_true (findFirst_spec _ hlt)
  congr 1; apply Fin.ext
  exact (weightedMonomialList_nodup D W).getElem_inj_iff.mp (hs.trans h.symm)

theorem unpackBivar_ne_zero {F : Type} [Field F] [DecidableEq F] {D W : Nat} (hD : 0 < D)
    {v : Fin (weightedMonomialList D W).length → F} (hv : ∃ c, v c ≠ 0) :
    ∃ (i : Fin (W + 1)) (j : Fin (W / D + 1)), unpackBivar (RingOps.ofField F) D W v i j ≠ 0 := by
  obtain ⟨c, hc⟩ := hv
  set p := (weightedMonomialList D W)[c.val]
  have hmem : (p.1, p.2) ∈ weightedMonomialList D W := List.getElem_mem c.isLt
  have hle := (mem_weightedMonomialList D W p.1 p.2 hD).mp hmem
  have hi : p.1 < W + 1 := by omega
  have hj : p.2 < W / D + 1 := by
    have : p.2 ≤ W / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; omega)
    omega
  exact ⟨⟨p.1, hi⟩, ⟨p.2, hj⟩, by rw [unpackBivar_at_monomial v c _ _ rfl]; exact hc⟩

theorem bivar_eval_eq_interp {F : Type} [Field F] [DecidableEq F] {D W m : Nat} (hD : 0 < D)
    (samples : Fin m → Option (F × F)) (v : Fin (weightedMonomialList D W).length → F)
    (r : Fin m) (t y : F) (hr : samples r = some (t, y)) :
    ((bivarToPoly (unpackBivar (RingOps.ofField F) D W v)).map (Polynomial.evalRingHom t)).eval y =
      ∑ c, interpMatrix (RingOps.ofField F) D W m samples r c * v c := by
  let P := unpackBivar (RingOps.ofField F) D W v
  have hlhs : ((bivarToPoly P).map (Polynomial.evalRingHom t)).eval y =
      ∑ p : Fin (W + 1) × Fin (W / D + 1), P p.1 p.2 * (t ^ p.1.val * y ^ p.2.val) := by
    unfold bivarToPoly bivarColPoly vecToPoly
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coe_evalRingHom,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs]
  let f : Fin (weightedMonomialList D W).length → Fin (W + 1) × Fin (W / D + 1) := fun c =>
    let p := (weightedMonomialList D W)[c.val]
    have hle := (mem_weightedMonomialList D W p.1 p.2 hD).mp (List.getElem_mem c.isLt)
    have hj : p.2 ≤ W / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; omega)
    (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ he
    have h1 := congrArg (fun x => x.1.val) he
    have h2 := congrArg (fun x => x.2.val) he
    exact Fin.ext ((weightedMonomialList_nodup D W).getElem_inj_iff.mp (Prod.ext h1 h2))
  have hsum_img : ∑ c, interpMatrix (RingOps.ofField F) D W m samples r c * v c =
      ∑ p ∈ Finset.univ.image f, P p.1 p.2 * (t ^ p.1.val * y ^ p.2.val) := by
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hPc : P (f c).1 (f c).2 = v c := unpackBivar_at_monomial v c (f c).1 (f c).2 rfl
    simp only [interpMatrix, hr, hPc, f]
    rw [show (RingOps.ofField F).mul (ringPow (RingOps.ofField F) t (weightedMonomialList D W)[c.val].1)
        (ringPow (RingOps.ofField F) y (weightedMonomialList D W)[c.val].2) =
        t ^ (weightedMonomialList D W)[c.val].1 * y ^ (weightedMonomialList D W)[c.val].2 by
      rw [← ringPow_ofField, ← ringPow_ofField]; rfl]
    ring
  rw [hsum_img]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
  have hP0 : P p.1 p.2 = 0 := by
    by_contra hne
    have hle := unpackBivar_weighted hD v p.1 p.2 hne
    have hmem := (mem_weightedMonomialList D W p.1.val p.2.val hD).mpr hle
    obtain ⟨idx, hidx, he⟩ := List.getElem_of_mem hmem
    apply hp
    refine Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  rw [hP0, zero_mul]

end NPOracle.WeakList
