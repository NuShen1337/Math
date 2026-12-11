module

public import Paper.SecretWeights
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace NuSeal.OriginalScalar
open Finset BatchCCA FiniteLaw
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

private abbrev M : ℕ := 2^1069
private abbrev raw (i : secretSlots) := rawWeight (signedSlot i)
private def completedWeight (w : secretSlots → ℕ) (m : ℕ) (i : secretSlots) :=
  w i + if signedSlot i=0 then m - ∑ j, w j else 0

local notation "eff" => completedWeight raw M

private theorem table_eq : secretWeights = List.ofFn (fun i : secretSlots => (signedSlot i,raw i)) := by
  apply List.ext_getElem
  · simp [secretWeights]
  · intro k hk hl
    have co (xs : List ℕ) : (xs >>= fun a => pure (a:ℤ)) = xs.map (fun a : ℕ => (a:ℤ)) := bind_pure_comp (m := List) (fun a : ℕ => (a:ℤ)) xs
    simp only [secretWeights,co,List.getElem_map,List.getElem_range,List.getElem_ofFn,signedSlot,raw,rawWeight,cutQ]
    rw [show 2*((k:ℤ)-47-1)+1=2*(k-47)-1 by ring]

private theorem slot_bounds (i : secretSlots) :
    lowCount (signedSlot i)*M ≤ 1000000*raw i ∧ 1000000*raw i ≤ highCount (signedSlot i)*M :=
  bucket_bounds _ (by dsimp [signedSlot];omega) (by have := i.isLt; dsimp [signedSlot];omega)

private theorem eq_zero (i : secretSlots) : signedSlot i=0 ↔ i=(47:secretSlots) := by
  change (i.val:ℤ)-47=0 ↔ _; rw [Fin.ext_iff]; change _ ↔ i.val=47; omega

private theorem weight_total (w : secretSlots → ℕ) (m : ℕ) :
    m ≤ ∑ i, completedWeight w m i := by
  simp only [completedWeight, eq_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

private theorem total_eff : M ≤ ∑ i,eff i :=
  weight_total raw M

private theorem nonzero_weight (w low : secretSlots → ℕ) (m : ℕ)
    (lower : ∀ i, low i * m ≤ 1000000 * w i)
    (mass : 500000 ≤ ∑ i, if signedSlot i = 0 then 0 else low i) :
    m ≤ 2 * ∑ i, if signedSlot i = 0 then 0 else w i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show (if signedSlot j = 0 then 0 else low j) * m ≤
        1000000 * (if signedSlot j = 0 then 0 else w j) by
      by_cases hz : signedSlot j = 0 <;> simp [hz, lower j])
  rw [← Finset.sum_mul, ← Finset.mul_sum] at h
  have g := (Nat.mul_le_mul_right m mass).trans h
  apply Nat.le_of_mul_le_mul_left (c := 500000) _ (by decide)
  simpa only [show 1000000 = 500000 * 2 by decide, Nat.mul_assoc] using g

private theorem weight_peak (w : secretSlots → ℕ) (m : ℕ) (i : secretSlots)
    (upper : 1000000 * w i ≤ 400000 * m)
    (other : m ≤ 2 * ∑ j, if signedSlot j = 0 then 0 else w j) :
    2 * completedWeight w m i ≤ m := by
  by_cases zero : signedSlot i = 0
  · have h : (∑ j : secretSlots, if signedSlot j = 0 then 0 else w j) + w i = ∑ j, w j := by
      rw [(eq_zero i).mp zero]
      have single : (∑ j : secretSlots, if j = 47 then w j else 0) = w 47 := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      rw [← single, ← Finset.sum_add_distrib]; simp only [eq_zero]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 47 <;> simp [hj]
    simp only [completedWeight, ite_eq_left zero]
    rw [← h]
    omega
  · simp only [completedWeight, ite_eq_right zero, add_zero]
    omega

private theorem eff_peak (i : secretSlots) : 2*eff i ≤ M :=
  weight_peak raw M i ((slot_bounds i).2.trans (Nat.mul_le_mul_right M (coarse_counts.1 i)))
    (nonzero_weight raw (fun j => lowCount (signedSlot j)) M
      (fun j => (slot_bounds j).1) coarse_counts.2.1)

private theorem weight_tail (w high : secretSlots → ℕ) (m : ℕ)
    (upper : ∀ i, 1000000 * w i ≤ high i * m)
    (mass : 1024 * (∑ i, if 3 < (signedSlot i).natAbs then high i else 0) ≤ 1000000) :
    1024 * (∑ i, if 3 < (signedSlot i).natAbs then completedWeight w m i else 0) ≤ m := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show 1000000 * (if 3 < (signedSlot j).natAbs then completedWeight w m j else 0) ≤
        (if 3 < (signedSlot j).natAbs then high j else 0) * m by
      by_cases tail : 3 < (signedSlot j).natAbs
      · have nz : signedSlot j ≠ 0 := by intro z; simp [z] at tail
        simpa [tail, completedWeight, nz] using upper j
      · simp [tail])
  rw [← Finset.mul_sum, ← Finset.sum_mul] at h
  have t := Nat.mul_le_mul_left 1024 h
  rw [← Nat.mul_assoc 1024 _ m] at t
  have hi := t.trans (Nat.mul_le_mul_right m mass)
  apply Nat.le_of_mul_le_mul_left (c := 1000000) _ (by decide)
  simpa only [Nat.mul_left_comm 1024 1000000] using hi

private theorem eff_tail : 1024*(∑ i : secretSlots,
    if 3 < (signedSlot i).natAbs then eff i else 0) ≤ M :=
  weight_tail raw (fun j => highCount (signedSlot j)) M
    (fun j => (slot_bounds j).2) coarse_counts.2.2

private def pick : List (ℤ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (j,k)::t, w => if w<k then j else pick t (w-k)

private def withExtra (d : ℕ) (b : ℤ × ℕ) := (b.1,b.2 + if b.1=0 then d else 0)
private theorem list_read (xs : List (ℤ × ℕ)) (w d a : ℕ) (hw : a ≤ w) :
    ((forIn (m := Id) xs (none,a) (secretWeightStep w d)).1).getD 0 = pick (xs.map (withExtra d)) (w-a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,k⟩
    rw [List.forIn_cons]; simp only [secretWeightStep,List.map_cons,withExtra,pick]
    let v := k + (if j=0 then d else 0)
    by_cases yes : w < a+k+(if j=0 then d else 0)
    · rw [ite_eq_left yes,ite_eq_left (show w-a<v by dsimp [v]; omega)]; rfl
    · rw [ite_eq_right yes,ite_eq_right (show ¬w-a<v by dsimp [v]; omega)]
      change ((forIn xs (none,a+k+(if j=0 then d else 0)) (secretWeightStep w d)).1).getD 0 = _
      rw [ih _ (by omega)]; congr 1; omega

private abbrev buckets := List.ofFn (fun i : secretSlots => (signedSlot i,eff i))

private theorem pick_table (weight : secretSlots → ℕ) (m w : ℕ) :
    readSecretWeights (List.ofFn (fun i => (signedSlot i, weight i))) m w =
      pick (List.ofFn (fun i => (signedSlot i, completedWeight weight m i))) w := by
  unfold readSecretWeights
  rw [list_read _ _ _ _ (Nat.zero_le _)]
  simp only [Nat.sub_zero, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    withExtra, completedWeight]

private theorem actual_pick (w : Word 1069) : secretValue w = pick buckets w.toNat := by
  change readSecretWeights secretWeights M w.toNat = _
  exact (congrArg (fun xs => readSecretWeights xs M w.toNat) table_eq).trans (pick_table raw M w.toNat)

private def counted (xs : List (ℤ × ℕ)) (P : ℤ → Prop) [DecidablePred P] :=
  (xs.map fun j => if P j.1 then j.2 else 0).sum

private theorem pick_count (xs : List (ℤ × ℕ)) (P : ℤ → Prop) [DecidablePred P] :
    (∑ w ∈ range (xs.map Prod.snd).sum, if P (pick xs w) then 1 else 0) = counted xs P := by
  induction xs with
  | nil => simp [counted]
  | cons x t ih =>
    rcases x with ⟨j,v⟩
    simp only [List.map_cons,List.sum_cons,Finset.sum_range_add]
    have left : (∑ w ∈ range v, if P (pick ((j,v)::t) w) then 1 else 0) = if P j then v else 0 := by
      by_cases yes : P j
      · rw [ite_eq_left yes]; exact (Finset.sum_congr (g := fun _ => (1:ℕ)) rfl (fun w hw => by simp [pick,mem_range.mp hw,yes])).trans (by simp)
      · rw [ite_eq_right yes]; apply Finset.sum_eq_zero; intro w hw; simp [pick,mem_range.mp hw,yes]
    rw [left]; simp only [pick,Nat.not_lt_of_ge (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left,ih,counted,List.map_cons,List.sum_cons]

private theorem histogram (P : ℤ → Prop) [DecidablePred P] :
    (mean fun w : Word 1069 => if P (secretValue w) then (1:ℝ) else 0) ≤
        (∑ i, if P (signedSlot i) then (eff i:ℝ) else 0)/M := by
  let f (w : ℕ) : ℕ := if P (pick buckets w) then 1 else 0
  have bound : M ≤ (buckets.map Prod.snd).sum := by unfold buckets; rw [List.map_ofFn,Fin.sum_ofFn]; exact total_eff
  have natbound := (Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.range_mono bound)
    (fun _ _ _ => Nat.zero_le _)).trans_eq (pick_count buckets P)
  have h : (∑ i : Fin M, f i.val) ≤ ∑ i : secretSlots, if P (signedSlot i) then eff i else 0 := by
    simpa only [Fin.sum_univ_eq_sum_range,counted,buckets,List.map_ofFn,Function.comp_def,List.sum_ofFn] using natbound
  let e : Fin M ≃ Word 1069 := ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩
  rw [← mean_equiv e]
  unfold mean
  simp only [actual_pick,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast h

theorem secret_support (w : Word 1069) : (secretValue w).natAbs ≤ 47 := by
  rw [actual_pick]
  have aux (xs : List (ℤ × ℕ)) (short : ∀ x ∈ xs, x.1.natAbs ≤ 47) (a : ℕ) : (pick xs a).natAbs ≤ 47 := by
    induction xs generalizing a with
    | nil => simp [pick]
    | cons x t ih =>
      rcases x with ⟨j,v⟩
      simp only [pick]; split
      · exact short _ List.mem_cons_self
      · exact ih (fun y hy => short _ (List.mem_cons_of_mem _ hy)) _
  apply aux; intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  dsimp [signedSlot]; have := i.isLt; omega

noncomputable def rawSecretLaw := (uniform : FiniteLaw (Word 1069)).push (fun w => (secretValue w : ZMod q))

theorem secret_peak (z : ZMod q) : rawSecretLaw.mass z ≤ 1/2 := by
  let atom (i : secretSlots) := (signedSlot i : ZMod q)
  have inj : Function.Injective atom := by
    intro i j eqn
    have eqv := (ZMod.intCast_eq_intCast_iff _ _ q).mp eqn
    have a := i.isLt; have b := j.isLt
    apply Fin.ext
    change ((i.val:ℤ)-47)%68719476767=((j.val:ℤ)-47)%68719476767 at eqv
    omega
  have one := histogram (fun j => (j:ZMod q)=z)
  rw [← avg_single rawSecretLaw z]
  unfold rawSecretLaw; rw [avg_push,avg_uniform]; apply one.trans
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr
  by_cases existsSlot : ∃ i,atom i=z
  · obtain ⟨i,rfl⟩ := existsSlot
    change (∑ j,if atom j=atom i then (eff j:ℝ) else 0) ≤ _
    simp only [inj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have a : (2:ℝ)*eff i ≤ M := by exact_mod_cast eff_peak i
    calc
      (eff i:ℝ) ≤ (M:ℝ)/2 := (le_div_iff₀ (by norm_num)).mpr ((mul_comm _ _).trans_le a)
      _ = _ := by ring
  · push Not at existsSlot
    change (∑ j,if atom j=z then (eff j:ℝ) else 0) ≤ _
    simp only [existsSlot,ite_false,Finset.sum_const_zero]; positivity

theorem secret_tail : (mean fun w : Word 1069 => if 3 < (secretValue w).natAbs then (1:ℝ) else 0) ≤ 1/1024 := by
  apply (histogram (fun j : ℤ => 3<j.natAbs)).trans; rw [div_le_iff₀ (by positivity : (0:ℝ)<M)]
  have h : (1024:ℝ)*(∑ i,if 3<(signedSlot i).natAbs then (eff i:ℝ) else 0) ≤ M := by exact_mod_cast eff_tail
  calc
    _ ≤ (M:ℝ)/1024 := (le_div_iff₀ (by norm_num)).mpr ((mul_comm _ _).trans_le h)
    _ = _ := by ring

end NuSeal.OriginalScalar
