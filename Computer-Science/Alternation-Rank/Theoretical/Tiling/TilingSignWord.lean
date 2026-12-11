import Theoretical.Tiling.TilingSignWordModel
import Theoretical.Tiling.TilingExecutable
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.GridTiling.TilingSignWord

open ClockedLayout (clockSlot replySlot)

variable {w d : Nat}

local notation "c" => w + w + 1
local notation "f" => Fintype.card (Feature w)
local notation "a" => Fintype.card (Check d)

@[simp] theorem role_clock (j : Fin c) : roleAt w d (clockSlot a f j) = clockRole j := by
  simp [roleAt, ClockedLayout.clockSlot]

@[simp] theorem role_feature (j : Fin f) :
    roleAt w d (ClockedLayout.featureSlot c a j) = featureRole ((standardLayout w d).feature.symm j) := by
  simp [roleAt, ClockedLayout.featureSlot]

@[simp] theorem role_check (i : Fin a) :
    roleAt w d (replySlot c f i) = checkRole ((standardLayout w d).check.symm i) := by
  simp [roleAt, ClockedLayout.replySlot]

private theorem guard_feature (i : Check d) (j : Feature w) :
    guarded (checkRole i) (featureRole j) = featureGuardBit i j := by
  cases i <;> cases j <;> rfl

private theorem guard_clock (i : Check d) (j : Fin c) :
    guarded (checkRole i) (clockRole j) = clockGuardBit i j := by
  cases i <;> by_cases h : j.val < w + w <;> simp [clockRole, h, checkRole, guarded, clockGuardBit]

private theorem guard_not_check (i j : Check d) : guarded (checkRole i) (checkRole j) = false := by
  cases i <;> cases j <;> rfl

private theorem guard_nearly (x : Fin c) (r : Role) : guarded (clockRole x) r = false := by
  by_cases h : x.val < w + w <;> simp [clockRole, h, guarded]

private theorem guard_nfeature (x : Feature w) (r : Role) : guarded (featureRole x) r = false := by
  cases x <;> rfl

private theorem dual_exact (i : Fin (queryCount w d)) (j : Fin i.val) :
    let col : Fin (queryCount w d) := ⟨j.val, j.isLt.trans i.isLt⟩
    guarded (roleAt w d i) (roleAt w d col) = (featureEdges (standardLayout w d) i j ||
      clockEdges (standardLayout w d) i j) := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [featureEdges, clockEdges, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro yes
    let col : Fin (queryCount w d) := ⟨j.val, j.isLt.trans i.isLt⟩
    change guarded (roleAt w d i) (roleAt w d col) = true at yes
    have rowCases : (∃ k : Fin c, i = clockSlot a f k) ∨ (∃ k : Fin f, i = ClockedLayout.featureSlot c a k) ∨
        ∃ k : Fin a, i = replySlot c f k := by
      exact Fin.addCases (fun k => Or.inl ⟨k, rfl⟩)
        (Fin.addCases (fun k => Or.inr (Or.inl ⟨k, rfl⟩)) (fun k => Or.inr (Or.inr ⟨k, rfl⟩))) i
    rcases rowCases with ⟨k, eq⟩ | ⟨k, eq⟩ | ⟨r, eq⟩
    · have role := congrArg (roleAt w d) eq
      simp only [role_clock] at role
      simp [role, guard_nearly] at yes
    · have role := congrArg (roleAt w d) eq
      simp only [role_feature] at role
      simp [role, guard_nfeature] at yes
    · have role := congrArg (roleAt w d) eq
      simp only [role_check] at role
      rw [role] at yes
      have colCases : (∃ k : Fin c, col = clockSlot a f k) ∨ (∃ k : Fin f, col = ClockedLayout.featureSlot c a k) ∨
          ∃ k : Fin a, col = replySlot c f k := by
        exact Fin.addCases (fun k => Or.inl ⟨k, rfl⟩)
          (Fin.addCases (fun k => Or.inr (Or.inl ⟨k, rfl⟩)) (fun k => Or.inr (Or.inr ⟨k, rfl⟩))) col
      rcases colCases with ⟨k, e⟩ | ⟨k, e⟩ | ⟨k, e⟩
      · rw [e, role_clock, guard_clock] at yes
        exact Or.inr ⟨r, k, ⟨eq, congrArg Fin.val e⟩, yes⟩
      · rw [e, role_feature, guard_feature] at yes
        exact Or.inl ⟨r, k, ⟨eq, congrArg Fin.val e⟩, yes⟩
      · rw [e, role_check, guard_not_check] at yes
        cases yes
  · rintro (⟨r, k, ⟨e, h⟩, ok⟩ | ⟨r, k, ⟨e, h⟩, ok⟩)
    · have col : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin (queryCount w d)) = ClockedLayout.featureSlot c a k := Fin.ext h
      have role := congrArg (roleAt w d) e
      rw [role, col, role_check, role_feature, guard_feature]
      exact ok
    · have col : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin (queryCount w d)) = clockSlot a f k := Fin.ext h
      have role := congrArg (roleAt w d) e
      rw [role, col, role_check, role_clock, guard_clock]
      exact ok

private theorem role_early (i : Fin (queryCount w d)) :
    early (roleAt w d i) = decide (i.val < c + f) := by
  refine Fin.addCases (fun k => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)) i
  · change early (roleAt w d (clockSlot a f k)) = decide (k.val < c + f)
    have h : k.val < c + f := by have := k.isLt; omega
    rw [role_clock]
    by_cases hp : k.val < w + w <;> simp [clockRole, hp, early] <;> omega
  · change early (roleAt w d (ClockedLayout.featureSlot c a k)) = decide (c + k.val < c + f)
    rw [role_feature]
    have h : c + k.val < c + f := by have := k.isLt; omega
    cases (standardLayout w d).feature.symm k <;> simp only [featureRole, early, h, decide_true]
  · change early (roleAt w d (replySlot c f k)) = decide (c + (f + k.val) < c + f)
    rw [role_check]
    have h : ¬ c + (f + k.val) < c + f := by omega
    cases (standardLayout w d).check.symm k <;> simp [checkRole, early]

private theorem role_is_clock (i : Fin (queryCount w d)) :
    clock (roleAt w d i) = decide (i.val < c) := by
  refine Fin.addCases (fun k => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)) i
  · change clock (roleAt w d (clockSlot a f k)) = decide (k.val < c)
    rw [role_clock]
    by_cases hp : k.val < w + w <;> simp [clockRole, hp, clock, k.isLt]
  · change clock (roleAt w d (ClockedLayout.featureSlot c a k)) = decide (c + k.val < c)
    rw [role_feature]
    cases (standardLayout w d).feature.symm k <;> simp [featureRole, clock]
  · change clock (roleAt w d (replySlot c f k)) = decide (c + (f + k.val) < c)
    rw [role_check]
    cases (standardLayout w d).check.symm k <;> simp [checkRole, clock]

theorem edge_eq_sign (negative : Bool) (i : Fin (queryCount w d)) (j : Fin i.val) :
    edge negative (roleAt w d i) (roleAt w d ⟨j.val, j.isLt.trans i.isLt⟩) =
      if negative then (compileSigns (standardLayout w d)).negative i j
      else (compileSigns (standardLayout w d)).positive i j := by
  have dual := dual_exact i j
  have combine : (decide (i.val < c + f) && decide (j.val < c)) =
      decide (j.val < c ∧ i.val < c + f) := by
    apply Bool.eq_iff_iff.mpr
    simp [and_comm]
  cases negative <;>
    simp only [edge, dual, role_early, role_is_clock, compileSigns, Bool.false_and, Bool.true_and,
      Bool.or_false, Bool.false_eq_true, ite_false, ite_true, combine, Bool.or_assoc]
  ac_rfl

theorem row_length (negative : Bool) (current : Role) (prior rest : List Role) :
    (row negative current prior rest).length = prior.length + (current :: rest).length := by
  simp only [row, List.length_append, List.length_map, List.length_replicate, List.length_cons]

theorem plane_length (negative : Bool) (prior suffix : List Role) :
    (planeFrom negative prior suffix).length = suffix.length * (prior.length + suffix.length) := by
  induction suffix generalizing prior with
  | nil => simp [planeFrom]
  | cons v suffix ih =>
    simp only [planeFrom, List.length_append, row_length, ih, List.length_cons, List.length_nil, Nat.zero_add]
    rw [Nat.add_mul, Nat.one_mul,
      show prior.length + 1 + suffix.length = prior.length + (suffix.length + 1) by omega, Nat.add_comm]

private theorem getD_left {α : Type} (xs ys : List α) (d : α) {j : Nat} (h : j < xs.length) :
    (xs ++ ys).getD j d = xs.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_right {α : Type} (xs ys : List α) (d : α) {j : Nat} (h : xs.length ≤ j) :
    (xs ++ ys).getD j d = ys.getD (j - xs.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem row_get (negative : Bool) (current : Role) (prior rest : List Role) (j : Nat) :
    (row negative current prior rest).getD j false =
      if j < prior.length then edge negative current (prior.getD j .address) else false := by
  unfold row
  by_cases h : j < prior.length
  · rw [getD_left _ _ _ (by simpa only [List.length_map] using h), ite_eq_left h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  · rw [getD_right _ _ _ (by simpa only [List.length_map] using Nat.le_of_not_gt h), ite_eq_right h]
    simp only [List.getD_eq_getElem?_getD, List.length_map, List.getElem?_replicate]
    split <;> rfl

private theorem plane_get (negative : Bool) (prior suffix : List Role) (i j : Nat)
    (hi : i < suffix.length) (hj : j < prior.length + suffix.length) :
    (planeFrom negative prior suffix).getD (i * (prior.length + suffix.length) + j) false =
      if j < prior.length + i then
        edge negative (suffix.getD i .address) ((prior ++ suffix).getD j .address)
      else false := by
  induction suffix generalizing prior i with
  | nil => simp at hi
  | cons current suffix ih =>
    let width := prior.length + (current :: suffix).length
    have len : (row negative current prior suffix).length = width := row_length _ _ _ _
    cases i with
    | zero =>
      simp only [planeFrom, Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.getD_cons_zero]
      rw [getD_left _ _ _ (by rw [len]; exact hj), row_get]
      by_cases h : j < prior.length
      · rw [getD_left _ _ _ h]
      · simp only [ite_eq_right h]
    | succ i =>
      have shift : (i + 1) * width + j - width = i * width + j := by rw [Nat.succ_mul]; omega
      have next : (prior ++ [current]).length + suffix.length = width := by
        simp only [width, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]; omega
      change (row negative current prior suffix ++ planeFrom negative (prior ++ [current]) suffix).getD
          ((i + 1) * width + j) false = _
      rw [getD_right _ _ _ (by rw [len, Nat.succ_mul]; omega), len, shift]
      have tail := ih (prior ++ [current]) i (Nat.lt_of_succ_lt_succ hi) (by rw [next]; exact hj)
      rw [next] at tail
      rw [tail]
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
        List.getD_cons_succ]
      rw [show prior.length + 1 + i = prior.length + (i + 1) by omega]

private theorem role_getD (w d : Nat) (i : Fin (queryCount w d)) :
    (roles w d).getD i.val .address = roleAt w d i := by
  have h : i.val < (roles w d).length := by simpa only [roles, List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_ofFn h

theorem plane_encode (negative : Bool) (w d : Nat) :
    planeFrom negative [] (roles w d) =
      ThresholdEncoding.encodeSign (if negative then (compileSigns (standardLayout w d)).negative
        else (compileSigns (standardLayout w d)).positive) := by
  let n := queryCount w d
  apply List.ext_getElem
  · simp only [plane_length, roles, List.length_ofFn, List.length_nil, Nat.zero_add,
      ThresholdEncoding.encodeSign, ThresholdEncoding.encodeTable]
  · intro k hk htarget
    have fit : k < n * n := by simpa only [plane_length, roles, List.length_ofFn, List.length_nil, Nat.zero_add] using hk
    let index : Fin (n * n) := ⟨k, fit⟩
    let ij := finProdFinEquiv.symm index
    have at_index : k = ij.1.val * n + ij.2.val := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply index)
      change ij.2.val + n * ij.1.val = k at h
      rw [Nat.mul_comm n] at h
      omega
    have get := plane_get negative [] (roles w d) ij.1.val ij.2.val
      (by simpa only [roles, List.length_ofFn] using ij.1.isLt)
      (by simpa only [roles, List.length_ofFn, List.length_nil, Nat.zero_add] using ij.2.isLt)
    have count : (roles w d).length = n := List.length_ofFn
    simp only [count, List.length_nil, Nat.zero_add, List.nil_append] at get
    rw [role_getD w d ij.1, role_getD w d ij.2, ← at_index, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some] at get
    rw [get]
    simp only [ThresholdEncoding.encodeSign, ThresholdEncoding.encodeTable, List.getElem_ofFn]
    change _ = if h : ij.2.val < ij.1.val then
      (if negative then (compileSigns (standardLayout w d)).negative
        else (compileSigns (standardLayout w d)).positive) ij.1 ⟨ij.2.val, h⟩ else false
    by_cases earlier : ij.2.val < ij.1.val
    · rw [ite_eq_left earlier, dite_eq_left earlier]
      cases negative <;> exact edge_eq_sign _ ij.1 ⟨ij.2.val, earlier⟩
    · simp only [ite_eq_right earlier, dite_eq_right earlier]

theorem planes_encode (w d : Nat) :
    planes (roles w d) = ThresholdEncoding.encodeSigns (compileSigns (standardLayout w d)) := by
  simp only [planes, plane_encode, Bool.false_eq_true, ite_false, ite_true, ThresholdEncoding.encodeSigns]

private theorem ofFn_castBack {α : Type} {m n : Nat} (h : m = n) (g : Fin m → α) :
    List.ofFn (fun i : Fin n => g ((finCongr h).symm i)) = List.ofFn g := by
  subst n
  rfl

private theorem ofFn_sum_equiv {A B C : Type} {m n : Nat} (left : A ≃ Fin m) (right : B ≃ Fin n)
    (g : A ⊕ B → C) :
    List.ofFn (fun i => g (((Equiv.sumCongr left right).trans finSumFinEquiv).symm i)) =
      List.ofFn (fun i => g (.inl (left.symm i))) ++ List.ofFn (fun i => g (.inr (right.symm i))) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append]

private theorem ofFn_product_const {α : Type} {m n : Nat} (g : Fin m → α) :
    List.ofFn (fun i : Fin (m * n) => g (finProdFinEquiv.symm i).1) =
      (List.finRange m).flatMap (fun i => List.replicate n (g i)) := by
  have block (i : Fin m) :
      List.ofFn (fun j : Fin n => g (finProdFinEquiv.symm
        ⟨i.val * n + j.val, by
          have hj := Nat.add_lt_add_left j.isLt (i.val * n)
          exact hj.trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n i.isLt)⟩).1) =
        List.replicate n (g i) := by
    rw [← List.ofFn_const]
    congr 1
    funext j
    have e : (⟨i.val * n + j.val, by
        have hj := Nat.add_lt_add_left j.isLt (i.val * n)
        exact hj.trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n i.isLt)⟩ : Fin (m * n)) =
        finProdFinEquiv (i, j) := by
      apply Fin.ext
      change i.val * n + j.val = j.val + n * i.val
      ac_rfl
    rw [e, Equiv.symm_apply_apply]
  rw [List.ofFn_mul]
  simp only [block, List.ofFn_eq_map, List.flatMap_def]

private theorem ofFn_match_blocks {A : Type} {n : Nat} (e : A ≃ Fin n) (role : Matching → Role) :
    List.ofFn (fun i => role (((Equiv.prodCongr matchingSlots e).trans finProdFinEquiv).symm i).1) =
      repeatedMatches role n := by
  change List.ofFn (fun i : Fin (4 * n) => role (matchingSlots.symm (finProdFinEquiv.symm i).1)) = _
  rw [ofFn_product_const (fun i : Fin 4 => role (matchingSlots.symm i)),
    show List.finRange 4 = [0, 1, 2, 3] by rfl]
  rfl

private theorem roles_clock (w : Nat) :
    List.ofFn (clockRole (w := w)) = List.replicate (w + w) .address ++ [.phase] := by
  rw [← List.ofFn_const, show ([.phase] : List Role) = List.ofFn (fun _ : Fin 1 => Role.phase) by rfl,
    ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [clockRole, j.isLt, Fin.append]
  · simp [clockRole, Fin.append]

private theorem roles_feature (w d : Nat) :
    List.ofFn (fun i => featureRole ((standardLayout w d).feature.symm i)) =
      [.realMark] ++ repeatedMatches .key (1 + (w + w)) := by
  let key := ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin (w + w)))).trans finSumFinEquiv)
  let fields := (Equiv.prodCongr matchingSlots key).trans finProdFinEquiv
  let e := (Equiv.sumCongr finOneEquiv.symm fields).trans finSumFinEquiv
  change List.ofFn (fun i => (fun j => featureRole (e.symm j)) ((finCongr _).symm i)) = _
  rw [ofFn_castBack _ (fun j => featureRole (e.symm j))]
  unfold e
  rw [ofFn_sum_equiv _ _ (featureRole (w := w))]
  change [.realMark] ++ List.ofFn (fun i => Role.key
    (((Equiv.prodCongr matchingSlots
      ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin (w + w)))).trans finSumFinEquiv)).trans
        finProdFinEquiv).symm i).1) = _
  rw [ofFn_match_blocks]

private theorem roles_check (w d : Nat) :
    List.ofFn (fun i => checkRole ((standardLayout w d).check.symm i)) =
      List.replicate d .uniqueCheck ++ repeatedMatches .pairCheck (d * d) := by
  let fields := (Equiv.prodCongr matchingSlots (finProdFinEquiv (m := d) (n := d))).trans finProdFinEquiv
  let e := (Equiv.sumCongr (Equiv.refl (Fin d)) fields).trans finSumFinEquiv
  change List.ofFn (fun i => (fun j => checkRole (e.symm j)) ((finCongr _).symm i)) = _
  rw [ofFn_castBack _ (fun j => checkRole (e.symm j))]
  unfold e
  rw [ofFn_sum_equiv _ _ (checkRole (d := d))]
  change List.ofFn (fun _ : Fin d => Role.uniqueCheck) ++ List.ofFn (fun i => Role.pairCheck
    (((Equiv.prodCongr matchingSlots (finProdFinEquiv (m := d) (n := d))).trans finProdFinEquiv).symm i).1) = _
  rw [List.ofFn_const, ofFn_match_blocks]

theorem roles_eq_blocks (w d : Nat) : roles w d = roleBlocks w d := by
  unfold roles roleAt roleBlocks
  change List.ofFn (Fin.append (clockRole (w := w))
    (Fin.append (fun i => featureRole ((standardLayout w d).feature.symm i))
      (fun i => checkRole ((standardLayout w d).check.symm i)))) = _
  rw [List.ofFn_fin_append, List.ofFn_fin_append, roles_clock, roles_feature, roles_check]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end NPOracle.GridTiling.TilingSignWord
