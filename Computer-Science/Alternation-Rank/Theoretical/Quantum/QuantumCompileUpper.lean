import Theoretical.Quantum.QuantumCompileUpperModel
import Theoretical.Quantum.QuantumCompile
import Theoretical.Witness.OrderedClassicalQuantumUpper
import Theoretical.Witness.ClassicalBitSchedule

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCompile

open GateCircuit
open OracleDiagonal.QuantumOracleCircuit (Layout)

section DeutschProofs

private def dAddr' (a d : Nat) (j : Fin (deutschPairs a)) (b : Fin d) : Fin (deutschWires a d) :=
  ⟨(finProdFinEquiv (j, b)).val, by have := (finProdFinEquiv (j, b)).isLt; unfold deutschWires; nlinarith⟩

private def dTgt' (a d : Nat) (j : Fin (deutschPairs a)) : Fin (deutschWires a d) :=
  ⟨deutschPairs a * d + j.val, by have := j.isLt; unfold deutschWires; nlinarith⟩

private def dCtrl' (a d : Nat) (j : Fin (deutschPairs a)) : Fin (deutschWires a d) :=
  ⟨deutschPairs a * d + deutschPairs a + j.val, by have := j.isLt; unfold deutschWires; nlinarith⟩

private def dOut' (a d : Nat) : Fin (deutschWires a d) :=
  ⟨deutschPairs a * d + deutschPairs a + deutschPairs a, by unfold deutschWires; nlinarith⟩

private theorem dAddr_inj (a d : Nat) {j₁ j₂ : Fin (deutschPairs a)} {b₁ b₂ : Fin d}
    (h : dAddr' a d j₁ b₁ = dAddr' a d j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hv := congrArg (Fin.val (n := deutschWires a d)) h
  dsimp only [dAddr'] at hv
  exact Prod.mk.inj (finProdFinEquiv.injective (Fin.ext hv))

private theorem dTgt_inj (a d : Nat) : Function.Injective (dTgt' a d) := fun i j h => by
  have hv := congrArg Fin.val h; dsimp [dTgt'] at hv; exact Fin.ext (by omega)

private theorem dCtrl_inj (a d : Nat) : Function.Injective (dCtrl' a d) := fun i j h => by
  have hv := congrArg Fin.val h; dsimp [dCtrl'] at hv; exact Fin.ext (by omega)

/-- Product state across all `m` Deutsch pairs with `addr` fixed to `0` and `out` fixed to `outBit`. -/
private noncomputable def prodState (a d : Nat)
    (α β : Fin (deutschPairs a) → Bool → ℂ) (outBit : Bool) : State (deutschWires a d) :=
  WithLp.toLp 2 fun b =>
    if (∀ j k, b (dAddr' a d j k) = false) ∧ b (dOut' a d) = outBit then
      (∏ j : Fin (deutschPairs a), α j (b (dCtrl' a d j))) *
        (∏ j : Fin (deutschPairs a), β j (b (dTgt' a d j)))
    else 0

private noncomputable def plusAmp : Bool → ℂ := fun _ => 1 / (Real.sqrt 2 : ℂ)
private noncomputable def minusAmp : Bool → ℂ := fun b => (if b then -1 else 1) / (Real.sqrt 2 : ℂ)
private def basisAmp (v : Bool) : Bool → ℂ := fun b => if b = v then 1 else 0

private theorem prodState_zero (a d : Nat) :
    prodState a d (fun _ => basisAmp false) (fun _ => basisAmp false) false =
      EuclideanSpace.single (fun _ => false) 1 := by
  classical
  apply PiLp.ext; intro b
  simp only [prodState, EuclideanSpace.single, PiLp.single_apply]
  by_cases hb : b = fun _ => false
  · subst hb; simp [basisAmp]
  · rw [ite_eq_right hb]
    by_cases hc : (∀ j k, b (dAddr' a d j k) = false) ∧ b (dOut' a d) = false
    · rw [ite_eq_left hc]
      have hex : ∃ i : Fin (deutschWires a d), b i = true := by
        by_contra! hall; apply hb; funext i; exact Bool.eq_false_iff.mpr (hall i)
      obtain ⟨i, hi⟩ := hex
      set m := deutschPairs a
      have hilt : i.val < m * d + m + m + 1 := by have := i.isLt; unfold deutschWires at this; omega
      by_cases h1 : i.val < m * d
      · let pair := finProdFinEquiv.symm ⟨i.val, h1⟩
        have heq : i = dAddr' a d pair.1 pair.2 := Fin.ext (by
          have hp := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i.val, h1⟩)
          simpa [dAddr', pair] using hp.symm)
        rw [heq, hc.1] at hi; cases hi
      · by_cases h2 : i.val < m * d + m
        · let j : Fin m := ⟨i.val - m * d, by omega⟩
          have hm : m * d = deutschPairs a * d := rfl
          have heq : i = dTgt' a d j := Fin.ext (by dsimp only [dTgt', j]; omega)
          have h0 : (∏ u : Fin m, basisAmp false (b (dTgt' a d u))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [basisAmp, ← heq, hi])
          rw [h0, mul_zero]
        · by_cases h3 : i.val < m * d + m + m
          · let j : Fin m := ⟨i.val - (m * d + m), by omega⟩
            have heq : i = dCtrl' a d j := Fin.ext (by change i.val = m * d + m + (i.val - (m * d + m)); omega)
            have h0 : (∏ u : Fin m, basisAmp false (b (dCtrl' a d u))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by simp [basisAmp, ← heq, hi])
            rw [h0, zero_mul]
          · have heq : i = dOut' a d := Fin.ext (by dsimp [dOut']; dsimp [m] at *; omega)
            rw [heq, hc.2] at hi; cases hi
    · rw [ite_eq_right hc]

private theorem eval_single_prod_ctrl (a d : Nat) (j : Fin (deutschPairs a))
    (α β : Fin (deutschPairs a) → Bool → ℂ) (outBit : Bool) :
    (mkH (dCtrl' a d j)).eval (prodState a d α β outBit) =
      prodState a d (Function.update α j fun c =>
        (if c then α j false - α j true else α j false + α j true) / (Real.sqrt 2 : ℂ)) β outBit := by
  apply PiLp.ext; intro b
  rw [Call.eval_mkH]
  have hcond : ∀ v : Bool,
      ((∀ u k, Function.update b (dCtrl' a d j) v (dAddr' a d u k) = false) ∧
        Function.update b (dCtrl' a d j) v (dOut' a d) = outBit) ↔
      ((∀ u k, b (dAddr' a d u k) = false) ∧ b (dOut' a d) = outBit) := by
    intro v
    have hna : ∀ u k, dAddr' a d u k ≠ dCtrl' a d j := fun u k h => by
      have := congrArg Fin.val h; dsimp [dAddr', dCtrl'] at this; have := (finProdFinEquiv (u, k)).isLt; omega
    have hno : dOut' a d ≠ dCtrl' a d j := fun h => by
      have := congrArg Fin.val h; dsimp [dOut', dCtrl'] at this; have := j.isLt; omega
    simp [hna, hno]
  have hβ : ∀ v : Bool, (∏ u, β u (Function.update b (dCtrl' a d j) v (dTgt' a d u))) =
      ∏ u, β u (b (dTgt' a d u)) := fun v => Finset.prod_congr rfl fun u _ => by
    have hnt : dTgt' a d u ≠ dCtrl' a d j := fun h => by
      have := congrArg Fin.val h; dsimp [dTgt', dCtrl'] at this; have := u.isLt; omega
    rw [Function.update_of_ne hnt]
  have hα : ∀ v : Bool, (∏ u, α u (Function.update b (dCtrl' a d j) v (dCtrl' a d u))) =
      α j v * ∏ u ∈ Finset.univ.erase j, α u (b (dCtrl' a d u)) := fun v => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; apply Finset.prod_congr rfl; intro u hu
    rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp hu).1 (dCtrl_inj a d h))]
  have hrhs : (∏ u, Function.update α j (fun c =>
        (if c then α j false - α j true else α j false + α j true) / (Real.sqrt 2 : ℂ)) u (b (dCtrl' a d u))) =
      ((if b (dCtrl' a d j) then α j false - α j true else α j false + α j true) / (Real.sqrt 2 : ℂ)) *
        ∏ u ∈ Finset.univ.erase j, α u (b (dCtrl' a d u)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; apply Finset.prod_congr rfl; intro u hu
    rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  change (if b (dCtrl' a d j) then prodState _ _ _ _ _ _ - prodState _ _ _ _ _ _
          else prodState _ _ _ _ _ _ + prodState _ _ _ _ _ _) / _ = prodState _ _ _ _ _ b
  dsimp only [prodState]
  simp only [hcond false, hcond true]
  by_cases hc : (∀ u k, b (dAddr' a d u k) = false) ∧ b (dOut' a d) = outBit
  · simp only [hc, hα, hβ, hrhs]
    cases b (dCtrl' a d j) <;> simp <;> ring
  · simp [hc]

private theorem eval_single_prod_tgtX (a d : Nat) (j : Fin (deutschPairs a))
    (α β : Fin (deutschPairs a) → Bool → ℂ) (outBit : Bool) :
    (mkX (dTgt' a d j)).eval (prodState a d α β outBit) =
      prodState a d α (Function.update β j fun c => β j (!c)) outBit := by
  apply PiLp.ext; intro b
  rw [Call.eval_mkX]
  have hna : ∀ u k, dAddr' a d u k ≠ dTgt' a d j := fun u k h => by
    have := congrArg Fin.val h; dsimp [dAddr', dTgt'] at this; have := (finProdFinEquiv (u, k)).isLt; omega
  have hno : dOut' a d ≠ dTgt' a d j := fun h => by
    have := congrArg Fin.val h; dsimp [dOut', dTgt'] at this; have := j.isLt; omega
  have hnc : ∀ u, dCtrl' a d u ≠ dTgt' a d j := fun u h => by
    have := congrArg Fin.val h; dsimp [dCtrl', dTgt'] at this; have := j.isLt; omega
  change prodState _ _ _ _ _ (flipBit (dTgt' a d j) b) = prodState _ _ _ _ _ b
  dsimp only [prodState, flipBit]
  simp only [Function.update_of_ne (hna _ _), Function.update_of_ne hno, Function.update_of_ne (hnc _)]
  split
  · congr 1; apply Finset.prod_congr rfl; intro u _
    by_cases hu : u = j
    · subst hu; simp
    · simp [Function.update_of_ne (show dTgt' a d u ≠ dTgt' a d j from fun h => hu (dTgt_inj a d h)),
        Function.update_of_ne hu]
  · rfl

private theorem eval_single_prod_tgtH (a d : Nat) (j : Fin (deutschPairs a))
    (α β : Fin (deutschPairs a) → Bool → ℂ) (outBit : Bool) :
    (mkH (dTgt' a d j)).eval (prodState a d α β outBit) =
      prodState a d α (Function.update β j fun c =>
        (if c then β j false - β j true else β j false + β j true) / (Real.sqrt 2 : ℂ)) outBit := by
  apply PiLp.ext; intro b
  rw [Call.eval_mkH]
  have hcond : ∀ v : Bool,
      ((∀ u k, Function.update b (dTgt' a d j) v (dAddr' a d u k) = false) ∧
        Function.update b (dTgt' a d j) v (dOut' a d) = outBit) ↔
      ((∀ u k, b (dAddr' a d u k) = false) ∧ b (dOut' a d) = outBit) := by
    intro v
    have hna : ∀ u k, dAddr' a d u k ≠ dTgt' a d j := fun u k h => by
      have := congrArg Fin.val h; dsimp [dAddr', dTgt'] at this; have := (finProdFinEquiv (u, k)).isLt; omega
    have hno : dOut' a d ≠ dTgt' a d j := fun h => by
      have := congrArg Fin.val h; dsimp [dOut', dTgt'] at this; have := j.isLt; omega
    simp [hna, hno]
  have hα : ∀ v : Bool, (∏ u, α u (Function.update b (dTgt' a d j) v (dCtrl' a d u))) =
      ∏ u, α u (b (dCtrl' a d u)) := fun v => Finset.prod_congr rfl fun u _ => by
    have hnc : dCtrl' a d u ≠ dTgt' a d j := fun h => by
      have := congrArg Fin.val h; dsimp [dCtrl', dTgt'] at this; have := j.isLt; omega
    rw [Function.update_of_ne hnc]
  have hβ : ∀ v : Bool, (∏ u, β u (Function.update b (dTgt' a d j) v (dTgt' a d u))) =
      β j v * ∏ u ∈ Finset.univ.erase j, β u (b (dTgt' a d u)) := fun v => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; apply Finset.prod_congr rfl; intro u hu
    rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp hu).1 (dTgt_inj a d h))]
  have hrhs : (∏ u, Function.update β j (fun c =>
        (if c then β j false - β j true else β j false + β j true) / (Real.sqrt 2 : ℂ)) u (b (dTgt' a d u))) =
      ((if b (dTgt' a d j) then β j false - β j true else β j false + β j true) / (Real.sqrt 2 : ℂ)) *
        ∏ u ∈ Finset.univ.erase j, β u (b (dTgt' a d u)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; apply Finset.prod_congr rfl; intro u hu
    rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  change (if b (dTgt' a d j) then prodState _ _ _ _ _ _ - prodState _ _ _ _ _ _
          else prodState _ _ _ _ _ _ + prodState _ _ _ _ _ _) / _ = prodState _ _ _ _ _ b
  dsimp only [prodState]
  simp only [hcond false, hcond true]
  by_cases hc : (∀ u k, b (dAddr' a d u k) = false) ∧ b (dOut' a d) = outBit
  · simp only [hc, hα, hβ, hrhs]
    cases b (dTgt' a d j) <;> simp <;> ring
  · simp [hc]

private theorem addrPrep_actsAs (a d : Nat) :
    ActsAs (deutschPairAddrGates a d) (fun _ => True)
      (fun b w =>
        if h : ∃ p : Fin (deutschPairs a) × Fin d, dAddr' a d p.1 p.2 = w then
          let p := h.choose
          Bool.xor (b w) (binaryTranscript d (2 * p.1.val + (if b (dCtrl' a d p.1) then 2 else 1)) p.2)
        else b w) := by
  let bitVal (j : Fin (deutschPairs a)) (k : Fin d) (b : Bits (deutschWires a d)) : Bool :=
    binaryTranscript d (2 * j.val + (if b (dCtrl' a d j) then 2 else 1)) k
  have hlane : ∀ j : Fin (deutschPairs a),
      let u := binaryTranscript d (2 * j.val + 1)
      let v := binaryTranscript d (2 * j.val + 2)
      ActsAs (setConstBits (dAddr' a d j) u ++ (List.finRange d).filterMap fun k =>
          if u k != v k then some (mkCNOT (dCtrl' a d j) (dAddr' a d j k) (fun h => by
            have := congrArg Fin.val h; dsimp [dCtrl', dAddr'] at this
            have := (finProdFinEquiv (j, k)).isLt; omega))
          else none)
        (fun _ => True)
        (fun b w => if h : ∃ k : Fin d, dAddr' a d j k = w then Bool.xor (b w) (bitVal j h.choose b) else b w) := by
    intro j u v
    have hca_ne : ∀ k : Fin d, dCtrl' a d j ≠ dAddr' a d j k := fun k h => by
      have := congrArg Fin.val h; dsimp [dCtrl', dAddr'] at this
      have := (finProdFinEquiv (j, k)).isLt; omega
    have hinj : Function.Injective (dAddr' a d j) := fun k₁ k₂ h => (dAddr_inj a d h).2
    have hset := setConstBits_actsAs (dAddr' a d j) u hinj
    have hcn : ∀ (ks : List (Fin d)),
        ActsAs (ks.filterMap fun k =>
          if u k != v k then some (mkCNOT (dCtrl' a d j) (dAddr' a d j k) (hca_ne k))
          else none)
          (fun _ => True)
          (condFlipList ks (fun k b => (u k != v k) && b (dCtrl' a d j)) (dAddr' a d j)) := by
      intro ks; induction ks with
      | nil => exact actsAs_nil _
      | cons k rest ih =>
        simp only [List.filterMap_cons]
        cases hne : (u k != v k)
        · simp only [Bool.false_eq_true, ite_false]
          exact actsAs_congr ih (fun b _ => by
            unfold condFlipList; simp only [List.foldr_cons, condFlip, hne, Bool.false_and,
              Bool.false_eq_true, ite_false])
        · simp only [ite_true]
          have hc := actsAs_mkCNOT (dCtrl' a d j) (dAddr' a d j k) (hca_ne k)
            (fun _ => True) (fun _ _ => trivial)
          exact actsAs_congr (actsAs_append hc ih (fun _ _ => trivial))
            (fun _ _ => by unfold condFlipList; simp only [List.foldr_cons, condFlip, cnotFlip, hne, Bool.true_and, Function.comp_apply])
    have hcn_full : ActsAs ((List.finRange d).filterMap fun k =>
          if u k != v k then some (mkCNOT (dCtrl' a d j) (dAddr' a d j k) (hca_ne k)) else none)
          (fun _ => True)
          (fun b w => if h : ∃ k : Fin d, dAddr' a d j k = w then
            Bool.xor (b w) ((u h.choose != v h.choose) && b (dCtrl' a d j)) else b w) := by
      refine actsAs_congr (hcn (List.finRange d)) (fun b _ => funext fun w => ?_)
      have hindep : ∀ k₁ k₂ c, ((u k₁ != v k₁) && flipBit (dAddr' a d j k₂) c (dCtrl' a d j)) =
          ((u k₁ != v k₁) && c (dCtrl' a d j)) := fun _ k₂ _ => by
        congr 1; exact Function.update_of_ne (fun h => by
          have := congrArg Fin.val h; dsimp [dCtrl', dAddr'] at this
          have := (finProdFinEquiv (j, k₂)).isLt; omega) _ _
      rw [condFlipList_spec _ (List.nodup_finRange _) _ _ hinj hindep]
      by_cases h1 : ∃ k ∈ List.finRange d, dAddr' a d j k = w
      · have h2 : ∃ k : Fin d, dAddr' a d j k = w := ⟨h1.choose, h1.choose_spec.2⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        rw [hinj (h1.choose_spec.2.trans h2.choose_spec.symm)]
      · have h2 : ¬ ∃ k : Fin d, dAddr' a d j k = w := by rintro ⟨k, hk⟩; exact h1 ⟨k, List.mem_finRange k, hk⟩
        rw [dite_eq_right h1, dite_eq_right h2]
    refine actsAs_congr (actsAs_append hset hcn_full (fun _ _ => trivial)) (fun b _ => funext fun w => ?_)
    dsimp only [Function.comp_apply]
    by_cases h : ∃ k : Fin d, dAddr' a d j k = w
    · simp only [dite_eq_left h]
      have hxor : ∀ x y c : Bool, Bool.xor (Bool.xor (b w) ((x != y) && c)) x =
          Bool.xor (b w) (if c then y else x) := by
        intro x y c; cases b w <;> cases x <;> cases y <;> cases c <;> rfl
      have hc := hxor (u h.choose) (v h.choose) (b (dCtrl' a d j))
      cases hb : b (dCtrl' a d j)
      · simp [bitVal, u, v, hb]
      · simpa [bitVal, u, v, hb] using hc
    · simp only [dite_eq_right h]
  have hbit_congr : ∀ {j₁ j₂ : Fin (deutschPairs a)} {k₁ k₂ : Fin d} {b₁ b₂ : Bits (deutschWires a d)},
      j₁ = j₂ → k₁ = k₂ → b₁ (dCtrl' a d j₁) = b₂ (dCtrl' a d j₂) → bitVal j₁ k₁ b₁ = bitVal j₂ k₂ b₂ := by
    rintro j _ k _ b₁ b₂ rfl rfl hb; simp [bitVal, hb]
  have hgen : ∀ (js : List (Fin (deutschPairs a))), js.Nodup →
      ActsAs (js.flatMap fun j =>
        let u := binaryTranscript d (2 * j.val + 1)
        let v := binaryTranscript d (2 * j.val + 2)
        setConstBits (dAddr' a d j) u ++ (List.finRange d).filterMap fun k =>
          if u k != v k then some (mkCNOT (dCtrl' a d j) (dAddr' a d j k) (fun h => by
            have := congrArg Fin.val h; dsimp [dCtrl', dAddr'] at this
            have := (finProdFinEquiv (j, k)).isLt; omega)) else none)
        (fun _ => True)
        (fun b w => if h : ∃ j ∈ js, ∃ k : Fin d, dAddr' a d j k = w then
          Bool.xor (b w) (bitVal h.choose h.choose_spec.2.choose b) else b w) := by
    intro js hnd; induction js with
    | nil => exact actsAs_congr (actsAs_nil _) (fun _ _ => by funext w; simp)
    | cons j rest ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      refine actsAs_congr (actsAs_append (hlane j) (ih hnd.2) (fun _ _ => trivial)) (fun b _ => funext fun w => ?_)
      dsimp only [Function.comp_apply]
      have hctrl_eq : (if h : ∃ r ∈ rest, ∃ k : Fin d, dAddr' a d r k = dCtrl' a d j then
          Bool.xor (b (dCtrl' a d j)) (bitVal h.choose h.choose_spec.2.choose b) else b (dCtrl' a d j)) =
          b (dCtrl' a d j) := by
        rw [dite_eq_right]; rintro ⟨r, _, k, he⟩
        have := congrArg Fin.val he; dsimp [dAddr', dCtrl'] at this; have := (finProdFinEquiv (r, k)).isLt; omega
      by_cases hj : ∃ k : Fin d, dAddr' a d j k = w
      · have hnr : ¬ ∃ r ∈ rest, ∃ k : Fin d, dAddr' a d r k = w := by
          rintro ⟨r, hr, k, he⟩; exact hnd.1 ((dAddr_inj a d (he.trans hj.choose_spec.symm)).1 ▸ hr)
        have hall : ∃ r ∈ j :: rest, ∃ k : Fin d, dAddr' a d r k = w := ⟨j, by simp, hj⟩
        have hr1 : hall.choose = j := (dAddr_inj a d (hall.choose_spec.2.choose_spec.trans hj.choose_spec.symm)).1
        have hk1 : hall.choose_spec.2.choose = hj.choose :=
          (dAddr_inj a d (hall.choose_spec.2.choose_spec.trans hj.choose_spec.symm)).2
        rw [dite_eq_left hj, dite_eq_right hnr, dite_eq_left hall]
        apply congrArg (Bool.xor (b w))
        have hbc : bitVal j hj.choose (fun w => if h : ∃ r ∈ rest, ∃ k, dAddr' a d r k = w then
            Bool.xor (b w) (bitVal h.choose h.choose_spec.2.choose b) else b w) = bitVal j hj.choose b := by
          exact congrArg (fun c : Bool => binaryTranscript d (2 * j.val + if c then 2 else 1) hj.choose) hctrl_eq
        rw [hbc]; exact hbit_congr hr1.symm hk1.symm (by rw [hr1])
      · rw [dite_eq_right hj]
        by_cases hr : ∃ r ∈ rest, ∃ k : Fin d, dAddr' a d r k = w
        · have hall : ∃ r ∈ j :: rest, ∃ k : Fin d, dAddr' a d r k = w :=
            ⟨hr.choose, List.mem_cons_of_mem _ hr.choose_spec.1, hr.choose_spec.2⟩
          rw [dite_eq_left hr, dite_eq_left hall]
          have hp := dAddr_inj a d (hr.choose_spec.2.choose_spec.trans hall.choose_spec.2.choose_spec.symm)
          exact congrArg (Bool.xor (b w)) (hbit_congr hp.1 hp.2 (by rw [hp.1]))
        · have hall : ¬ ∃ r ∈ j :: rest, ∃ k : Fin d, dAddr' a d r k = w := by
            rintro ⟨r, hrm, hk⟩; rcases List.mem_cons.mp hrm with rfl | hr'
            · exact hj hk
            · exact hr ⟨r, hr', hk⟩
          rw [dite_eq_right hr, dite_eq_right hall]
  refine actsAs_congr (hgen (List.finRange (deutschPairs a)) (List.nodup_finRange _))
    (fun b _ => funext fun w => ?_)
  by_cases h1 : ∃ j ∈ List.finRange (deutschPairs a), ∃ k : Fin d, dAddr' a d j k = w
  · have h2 : ∃ p : Fin (deutschPairs a) × Fin d, dAddr' a d p.1 p.2 = w :=
      ⟨(h1.choose, h1.choose_spec.2.choose), h1.choose_spec.2.choose_spec⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    have hp := dAddr_inj a d (h1.choose_spec.2.choose_spec.trans h2.choose_spec.symm)
    exact congrArg (Bool.xor (b w)) (hbit_congr hp.1 hp.2 (by rw [hp.1]))
  · have h2 : ¬ ∃ p : Fin (deutschPairs a) × Fin d, dAddr' a d p.1 p.2 = w := by
      rintro ⟨⟨j, k⟩, h⟩; exact h1 ⟨j, List.mem_finRange j, k, h⟩
    rw [dite_eq_right h1, dite_eq_right h2]

private theorem xor_pair_diffs (a : Nat) (i : Fin (a + 1)) :
    (List.finRange (deutschPairs a)).foldr
      (fun j acc => Bool.xor (Bool.xor (thresholdAnswer i ⟨2 * j.val + 1, by
        have := j.isLt; unfold deutschPairs at this; omega⟩)
        (thresholdAnswer i ⟨2 * j.val + 2, by have := j.isLt; unfold deutschPairs at this; omega⟩)) acc) false =
    parityLabel i := by
  have hterm (j : Fin (deutschPairs a)) :
      Bool.xor (thresholdAnswer i ⟨2 * j.val + 1, by have := j.isLt; unfold deutschPairs at this; omega⟩)
        (thresholdAnswer i ⟨2 * j.val + 2, by have := j.isLt; unfold deutschPairs at this; omega⟩) =
        decide (i.val = 2 * j.val + 1) := by
    unfold thresholdAnswer; by_cases h1 : 2 * j.val + 1 ≤ i.val
    · by_cases h2 : 2 * j.val + 2 ≤ i.val
      · simp [h1, h2, show i.val ≠ 2 * j.val + 1 by omega]
      · simp [show i.val = 2 * j.val + 1 by omega]
    · simp [h1, show ¬ 2 * j.val + 2 ≤ i.val by omega, show i.val ≠ 2 * j.val + 1 by omega]
  have hgen : ∀ (js : List (Fin (deutschPairs a))), js.Nodup →
      js.foldr (fun j acc => Bool.xor (decide (i.val = 2 * j.val + 1)) acc) false =
        js.any (fun j => decide (i.val = 2 * j.val + 1)) := by
    intro js hnd; induction js with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.foldr_cons, List.any_cons, ih hnd.2]
      by_cases hj : i.val = 2 * j.val + 1
      · have hnr : rest.any (fun r => decide (i.val = 2 * r.val + 1)) = false := by
          rw [List.any_eq_false]; intro r hr
          simp only [decide_eq_true_eq]
          intro he; exact hnd.1 (show j ∈ rest by rwa [show j = r from Fin.ext (by omega)])
        rw [hnr, decide_eq_true hj]; rfl
      · simp [hj]
  have hcongr_gen : ∀ (js : List (Fin (deutschPairs a))),
      js.foldr (fun j acc => Bool.xor (Bool.xor (thresholdAnswer i ⟨2 * j.val + 1, by have := j.isLt; unfold deutschPairs at this; omega⟩)
        (thresholdAnswer i ⟨2 * j.val + 2, by have := j.isLt; unfold deutschPairs at this; omega⟩)) acc) false =
      js.foldr (fun j acc => Bool.xor (decide (i.val = 2 * j.val + 1)) acc) false := by
    intro js; induction js with
    | nil => rfl
    | cons j rs _ => simp only [List.foldr_cons, hterm]
  rw [hcongr_gen, hgen _ (List.nodup_finRange _)]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq, parityLabel, beq_iff_eq]
  constructor
  · rintro ⟨j, hj⟩; omega
  · intro hi; exact ⟨⟨i.val / 2, by unfold deutschPairs; have := i.isLt; omega⟩, by dsimp; omega⟩

/-- Resource accounting and gate-alphabet restriction for `deutschProgram`. -/
theorem deutschProgram_resources (a d : Nat) :
    let p := deutschProgram a d
    p.rounds = 1 ∧
    p.totalQueries = (a + 1) / 2 ∧
    p.widthAt 0 = (a + 1) / 2 ∧
    p.totalWires = ((a + 1) / 2) * (d + 2) + 1 ∧
    p.workspaceWires = (a + 1) / 2 + 1 ∧
    p.gateCount = 7 * ((a + 1) / 2) + 2 * (deutschPairAddrGates a d).length ∧
    p.gateCount ≤ ((a + 1) / 2) * (4 * d + 7) ∧
    UsesOnlyXHCNOT p.prepare ∧
    ∀ s ∈ p.stages, UsesOnlyXHCNOT s.gates := by
  have haddr_len : (deutschPairAddrGates a d).length ≤ 2 * (deutschPairs a * d) := by
    have h1 : ∀ j ∈ List.finRange (deutschPairs a),
        (setConstBits (dAddr' a d j) (binaryTranscript d (2 * j.val + 1)) ++
          (List.finRange d).filterMap fun b =>
            if binaryTranscript d (2 * j.val + 1) b != binaryTranscript d (2 * j.val + 2) b then
              some (mkCNOT (dCtrl' a d j) (dAddr' a d j b) (fun h => by
                have := congrArg Fin.val h; dsimp [dCtrl', dAddr'] at this
                have := (finProdFinEquiv (j, b)).isLt; omega)) else none).length ≤ 2 * d := by
      intro j _
      rw [List.length_append]
      have ha := setConstBits_length (dAddr' a d j) (binaryTranscript d (2 * j.val + 1))
      have hb : ((List.finRange d).filterMap fun b =>
          if binaryTranscript d (2 * j.val + 1) b != binaryTranscript d (2 * j.val + 2) b then
            some (mkCNOT (dCtrl' a d j) (dAddr' a d j b) (fun h => by
              have := congrArg Fin.val h; dsimp [dCtrl', dAddr'] at this
              have := (finProdFinEquiv (j, b)).isLt; omega)) else none).length ≤ d :=
        (List.length_filterMap_le _ _).trans_eq List.length_finRange
      omega
    have hfm : ∀ (xs : List (Fin (deutschPairs a))) (g : Fin (deutschPairs a) → List (Call elementaryLib (deutschWires a d))),
        (∀ x ∈ xs, (g x).length ≤ 2 * d) → (xs.flatMap g).length ≤ xs.length * (2 * d) := by
      intro xs g hg; induction xs with
      | nil => simp
      | cons x rs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        exact (Nat.add_le_add (hg x List.mem_cons_self)
          (ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)))).trans_eq (Nat.add_comm _ _)
    have := hfm (List.finRange (deutschPairs a)) _ h1
    simp only [List.length_finRange] at this
    change (deutschPairAddrGates a d).length ≤ _ at this
    nlinarith
  have haddr_cls : UsesOnlyXHCNOT (deutschPairAddrGates a d) := by
    intro g hg; simp only [deutschPairAddrGates, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_append, List.mem_filterMap] at hg
    rcases hg with ⟨j, hs | ⟨b, hb⟩⟩
    · exact setConstBits_xhcnot _ _ g hs
    · split at hb <;> simp at hb; subst hb; exact .inr (.inr rfl)
  have hflat_len : ∀ {α β : Type} (xs : List α) (g : α → List β),
      (∀ x ∈ xs, (g x).length = 3) → (xs.flatMap g).length = 3 * xs.length := by
    intro α β xs g hg; induction xs with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ,
        hg _ List.mem_cons_self, ih (fun _ hy => hg _ (List.mem_cons_of_mem _ hy))]
      omega
  have hgc : (deutschProgram a d).gateCount = 7 * ((a + 1) / 2) + 2 * (deutschPairAddrGates a d).length := by
    simp only [deutschProgram, GateQueryProgram.gateCount, List.length_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_reverse, List.length_map,
      List.length_finRange, Nat.add_zero]
    rw [hflat_len (List.finRange (deutschPairs a)) _ (fun _ _ => rfl),
        hflat_len (List.finRange (deutschPairs a)) _ (fun _ _ => rfl), List.length_finRange]
    unfold deutschPairs; omega
  refine ⟨rfl, ?_, rfl, rfl, ?_, hgc, by rw [hgc]; unfold deutschPairs at haddr_len; nlinarith, ?_, ?_⟩
  · simp [deutschProgram, GateQueryProgram.totalQueries, GateQueryProgram.schedule, deutschPairs]
  · simp only [deutschProgram, GateQueryProgram.workspaceWires, GateStage.workspaceWires,
      List.foldr_cons, List.foldr_nil, deutschWires, deutschPairs]
    have hmul : (a + 1) / 2 * (d + 2) = (a + 1) / 2 * d + (a + 1) / 2 + (a + 1) / 2 := by ring
    have h1 : (a + 1) / 2 * (d + 2) + 1 - ((a + 1) / 2 * d + (a + 1) / 2) = (a + 1) / 2 + 1 := by omega
    rw [h1]; exact min_eq_left (by omega)
  · intro g hg; simp only [deutschProgram, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨j, rfl | rfl | rfl⟩ | ha
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact haddr_cls g ha
  · intro s hs; simp only [deutschProgram, List.mem_singleton] at hs; subst hs
    intro g hg; simp only [List.mem_append, List.mem_reverse, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (ha | ⟨j, rfl | rfl | rfl⟩) | ⟨j, rfl⟩
    · exact haddr_cls g ha
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr rfl)

/-- UQ4 concrete exactness: `deutschProgram a d` solves `OP_a` with probability `1` on every rank
`i : Fin (a + 1)` whenever `a + 2 ≤ 2 ^ d` (in particular for `d = Nat.clog 2 (a + 2)`). -/
theorem deutschProgram_exact (a d : Nat) (hd : a + 2 ≤ 2 ^ d) (f : Fin (a + 2) → Bool) :
    (deutschProgram a d).successProb f
      ((List.finRange (deutschPairs a)).foldr
        (fun j acc => Bool.xor (Bool.xor (f ⟨2 * j.val + 1, by have := j.isLt; unfold deutschPairs at this; omega⟩)
          (f ⟨2 * j.val + 2, by have := j.isLt; unfold deutschPairs at this; omega⟩)) acc) false) = 1 := by
  have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hH0 : (fun c => (if c then basisAmp false false - basisAmp false true
      else basisAmp false false + basisAmp false true) / (Real.sqrt 2 : ℂ)) = plusAmp := by
    funext c; cases c <;> simp [basisAmp, plusAmp]
  have hX0 : (fun c => basisAmp false (!c)) = basisAmp true := by
    funext c; cases c <;> rfl
  have hH1 : (fun c => (if c then basisAmp true false - basisAmp true true
      else basisAmp true false + basisAmp true true) / (Real.sqrt 2 : ℂ)) = minusAmp := by
    funext c; cases c <;> simp [basisAmp, minusAmp]
  have hHm : (fun c => (if c then minusAmp false - minusAmp true
      else minusAmp false + minusAmp true) / (Real.sqrt 2 : ℂ)) = basisAmp true := by
    funext c; cases c <;> simp [minusAmp, basisAmp]
    · ring
    · field_simp; rw [hsq]; ring
  have hX1 : (fun c => basisAmp true (!c)) = basisAmp false := by
    funext c; cases c <;> rfl
  let m := deutschPairs a
  have hinit_fold : ∀ (js : List (Fin m)), js.Nodup →
      ∀ (α β : Fin m → Bool → ℂ) (fα fβ : (Bool → ℂ) → (Bool → ℂ))
        (g : Fin m → List (Call elementaryLib (deutschWires a d))),
      (∀ j u v, eval (g j) (prodState a d u v false) =
        prodState a d (Function.update u j (fα (u j))) (Function.update v j (fβ (v j))) false) →
      eval (js.flatMap g) (prodState a d α β false) =
        prodState a d (fun j => if j ∈ js then fα (α j) else α j)
          (fun j => if j ∈ js then fβ (β j) else β j) false := by
    intro js hnd; induction js with
    | nil => intro α β _ _ _ _; simp
    | cons j rest ih =>
      intro α β fα fβ g hg
      simp only [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, eval_append, hg]
      rw [ih hnd.2 _ _ _ _ _ hg]
      have hα_eq : (fun u => if u ∈ rest then fα (Function.update α j (fα (α j)) u) else Function.update α j (fα (α j)) u) =
          fun u => if u ∈ j :: rest then fα (α u) else α u := by
        funext u; by_cases hur : u ∈ rest
        · have huj : u ≠ j := fun h => hnd.1 (h ▸ hur); simp [hur, huj]
        · by_cases huj : u = j
          · subst huj; simp [hur]
          · simp [hur, huj]
      have hβ_eq : (fun u => if u ∈ rest then fβ (Function.update β j (fβ (β j)) u) else Function.update β j (fβ (β j)) u) =
          fun u => if u ∈ j :: rest then fβ (β u) else β u := by
        funext u; by_cases hur : u ∈ rest
        · have huj : u ≠ j := fun h => hnd.1 (h ▸ hur); simp [hur, huj]
        · by_cases huj : u = j
          · subst huj; simp [hur]
          · simp [hur, huj]
      rw [hα_eq, hβ_eq]
  have hprep_init : eval ((List.finRange m).flatMap fun j =>
      [mkH (dCtrl' a d j), mkX (dTgt' a d j), mkH (dTgt' a d j)])
      (EuclideanSpace.single (fun _ => false) 1) =
      prodState a d (fun _ => plusAmp) (fun _ => minusAmp) false := by
    rw [← prodState_zero]
    have h := hinit_fold (List.finRange m) (List.nodup_finRange _)
      (fun _ => basisAmp false) (fun _ => basisAmp false)
      (fun fn c => (if c then fn false - fn true else fn false + fn true) / (Real.sqrt 2 : ℂ))
      (fun fn c => (if c then fn true - fn false else fn true + fn false) / (Real.sqrt 2 : ℂ))
      (fun j => [mkH (dCtrl' a d j), mkX (dTgt' a d j), mkH (dTgt' a d j)])
      (fun j u v => by
        simp only [eval_cons, eval_nil, eval_single_prod_ctrl, eval_single_prod_tgtX, eval_single_prod_tgtH,
          Function.update_self, Function.update_idem, Bool.not_false, Bool.not_true])
    rw [h]; congr 1 <;> (funext j c; simp only [List.mem_finRange, ite_true]; cases c <;> simp [basisAmp, plusAmp, minusAmp])
  -- Oracle + address prep/unprep directly gives a phase kickback on each `ctrl j`.
  let uCut (j : Fin m) : Fin (a + 2) := ⟨2 * j.val + 1, by have := j.isLt; dsimp [m, deutschPairs] at this; omega⟩
  let vCut (j : Fin m) : Fin (a + 2) := ⟨2 * j.val + 2, by have := j.isLt; dsimp [m, deutschPairs] at this; omega⟩
  let kicked (j : Fin m) : Bool → ℂ := fun c =>
    (if c then (if f (vCut j) then -1 else 1) else (if f (uCut j) then -1 else 1)) / (Real.sqrt 2 : ℂ)
  let stage := (deutschProgram a d).stages.head (by simp [deutschProgram])
  have haddr_flip := addrPrep_actsAs a d
  let addrFlip (b : Bits (deutschWires a d)) : Bits (deutschWires a d) := fun w =>
    if h : ∃ p : Fin m × Fin d, dAddr' a d p.1 p.2 = w then
      Bool.xor (b w) (binaryTranscript d (2 * h.choose.1.val + (if b (dCtrl' a d h.choose.1) then 2 else 1)) h.choose.2)
    else b w
  have horacle_eq : stage.applyOracle f (eval (deutschPairAddrGates a d)
      (prodState a d (fun _ => plusAmp) (fun _ => minusAmp) false)) =
      eval (deutschPairAddrGates a d) (prodState a d kicked (fun _ => minusAmp) false) := by
    apply PiLp.ext; intro b
    have hbasis_addr : ∀ (c : Bits (deutschWires a d)) (j : Fin m) (k : Fin d),
        (stage.layout.basis c).1 j k = c (dAddr' a d j k) := fun _ _ _ => rfl
    have hbasis_tgt : ∀ (c : Bits (deutschWires a d)) (j : Fin m),
        (stage.layout.basis c).2.1 j = c (dTgt' a d j) := fun _ _ => rfl
    have hbasis_ctrl : ∀ (c : Bits (deutschWires a d)) (j : Fin m),
        (stage.layout.basis c).2.2 ⟨j.val, by
          have hj := j.isLt
          have hm : deutschPairs a * (d + 2) = deutschPairs a * d + deutschPairs a + deutschPairs a := by ring
          change j.val < deutschPairs a * (d + 2) + 1 - (deutschPairs a * d + deutschPairs a)
          dsimp [m] at hj; omega⟩ =
          c (dCtrl' a d j) := fun c j => by
      rw [layout_basis_work]; congr 1
    have hbasis_out : ∀ (c : Bits (deutschWires a d)),
        (stage.layout.basis c).2.2 ⟨m, by
          have hm : deutschPairs a * (d + 2) = deutschPairs a * d + deutschPairs a + deutschPairs a := by ring
          change deutschPairs a < deutschPairs a * (d + 2) + 1 - (deutschPairs a * d + deutschPairs a)
          omega⟩ =
          c (dOut' a d) := fun c => by
      rw [layout_basis_work]; congr 1
    let b' : Bits (deutschWires a d) :=
      stage.layout.basis.symm (batchFlip (f ∘ binaryCutDecode a d) (stage.layout.basis b))
    have hb'_addr : ∀ j k, b' (dAddr' a d j k) = b (dAddr' a d j k) := fun j k => by
      rw [← hbasis_addr b' j k, Equiv.apply_symm_apply]; rfl
    have hb'_tgt : ∀ j, b' (dTgt' a d j) =
        Bool.xor (b (dTgt' a d j)) (f (binaryCutDecode a d fun k => b (dAddr' a d j k))) := fun j => by
      rw [← hbasis_tgt b' j, Equiv.apply_symm_apply]; rfl
    have hb'_ctrl : ∀ j, b' (dCtrl' a d j) = b (dCtrl' a d j) := fun j => by
      rw [← hbasis_ctrl b' j, Equiv.apply_symm_apply]; rfl
    have hb'_out : b' (dOut' a d) = b (dOut' a d) := by
      rw [← hbasis_out b', Equiv.apply_symm_apply]; rfl
    change eval (deutschPairAddrGates a d) (prodState a d (fun _ => plusAmp) (fun _ => minusAmp) false) b' =
      eval (deutschPairAddrGates a d) (prodState a d kicked (fun _ => minusAmp) false) b
    rw [haddr_flip _ (fun _ h => (h trivial).elim) b', haddr_flip _ (fun _ h => (h trivial).elim) b]
    simp only [decide_true, ite_true]
    have haf_addr : ∀ (c : Bits (deutschWires a d)) (j : Fin m) (k : Fin d),
        addrFlip c (dAddr' a d j k) =
          Bool.xor (c (dAddr' a d j k)) (binaryTranscript d (2 * j.val + (if c (dCtrl' a d j) then 2 else 1)) k) := by
      intro c j k
      have hex : ∃ p : Fin m × Fin d, dAddr' a d p.1 p.2 = dAddr' a d j k := ⟨(j, k), rfl⟩
      simp only [addrFlip, dite_eq_left hex]
      have hp := dAddr_inj a d hex.choose_spec
      rw [hp.1, hp.2]
    have haf_ctrl : ∀ c j, addrFlip c (dCtrl' a d j) = c (dCtrl' a d j) := by
      intro c j; dsimp only [addrFlip]; rw [dite_eq_right]
      rintro ⟨⟨u, k⟩, h⟩; have := congrArg Fin.val h; dsimp [dAddr', dCtrl'] at this
      have := (finProdFinEquiv (u, k)).isLt; omega
    have haf_tgt : ∀ c j, addrFlip c (dTgt' a d j) = c (dTgt' a d j) := by
      intro c j; dsimp only [addrFlip]; rw [dite_eq_right]
      rintro ⟨⟨u, k⟩, h⟩; have := congrArg Fin.val h; dsimp [dAddr', dTgt'] at this
      have := (finProdFinEquiv (u, k)).isLt; omega
    have haf_out : ∀ c, addrFlip c (dOut' a d) = c (dOut' a d) := by
      intro c; dsimp only [addrFlip]; rw [dite_eq_right]
      rintro ⟨⟨u, k⟩, h⟩; have := congrArg Fin.val h; dsimp [dAddr', dOut'] at this
      have := (finProdFinEquiv (u, k)).isLt; omega
    change prodState a d (fun _ => plusAmp) (fun _ => minusAmp) false (addrFlip b') =
      prodState a d kicked (fun _ => minusAmp) false (addrFlip b)
    dsimp only [prodState]
    simp only [haf_addr, haf_ctrl, haf_tgt, haf_out, hb'_addr, hb'_ctrl, hb'_tgt, hb'_out]
    by_cases hc : (∀ j k, Bool.xor (b (dAddr' a d j k))
        (binaryTranscript d (2 * j.val + (if b (dCtrl' a d j) then 2 else 1)) k) = false) ∧ b (dOut' a d) = false
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hdec_j : ∀ j : Fin m, binaryCutDecode a d (fun k => b (dAddr' a d j k)) =
          if b (dCtrl' a d j) then vCut j else uCut j := by
        intro j
        have hbits : (fun k => b (dAddr' a d j k)) =
            binaryTranscript d (2 * j.val + (if b (dCtrl' a d j) then 2 else 1)) := by
          funext k; have hx := hc.1 j k
          generalize b (dAddr' a d j k) = bx at hx ⊢
          generalize binaryTranscript d (2 * j.val + (if b (dCtrl' a d j) then 2 else 1)) k = tx at hx ⊢
          cases bx <;> cases tx <;> first | rfl | exact absurd hx (by decide)
        rw [hbits]; apply Fin.ext
        simp only [binaryCutDecode, binaryValue_encode]
        cases hcj : b (dCtrl' a d j)
        · have hjlt := j.isLt; dsimp [m, deutschPairs] at hjlt
          simp only [Bool.false_eq_true, ite_false, uCut]
          rw [Nat.mod_eq_of_lt (by omega), min_eq_right (by omega)]
        · have hjlt := j.isLt; dsimp [m, deutschPairs] at hjlt
          simp only [ite_true, vCut]
          rw [Nat.mod_eq_of_lt (by omega), min_eq_right (by omega)]
      have hminus_flip : ∀ (bit flag : Bool), minusAmp (Bool.xor bit flag) =
          (if flag then -1 else 1) * minusAmp bit := by
        intro bit flag; cases bit <;> cases flag <;> simp [minusAmp] <;> ring
      simp_rw [hdec_j, hminus_flip, Finset.prod_mul_distrib]
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
      dsimp only [plusAmp, kicked]
      cases b (dCtrl' a d j) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        (split <;> ring)
    · rw [ite_eq_right hc, ite_eq_right hc]
  let diffBit (j : Fin m) : Bool := Bool.xor (f (uCut j)) (f (vCut j))
  let postAmp (j : Fin m) : Bool → ℂ := fun c =>
    (if f (uCut j) then -1 else 1) * basisAmp (diffBit j) c
  have hfin_fold : eval ((List.finRange m).flatMap fun j =>
      [mkH (dCtrl' a d j), mkH (dTgt' a d j), mkX (dTgt' a d j)])
      (prodState a d kicked (fun _ => minusAmp) false) =
      prodState a d postAmp (fun _ => basisAmp false) false := by
    have h := hinit_fold (List.finRange m) (List.nodup_finRange _)
      kicked (fun _ => minusAmp)
      (fun fn c => (if c then fn false - fn true else fn false + fn true) / (Real.sqrt 2 : ℂ))
      (fun fn c => (if !c then fn false - fn true else fn false + fn true) / (Real.sqrt 2 : ℂ))
      (fun j => [mkH (dCtrl' a d j), mkH (dTgt' a d j), mkX (dTgt' a d j)])
      (fun j u v => by
        simp only [eval_cons, eval_nil, eval_single_prod_ctrl, eval_single_prod_tgtH, eval_single_prod_tgtX,
          Function.update_self, Function.update_idem])
    have hadd2 : ∀ x y : ℂ, (x / (Real.sqrt 2 : ℂ) + y / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = (x + y) / 2 := by
      intro x y; rw [← add_div, div_div, ← sq, hsq]
    have hsub2 : ∀ x y : ℂ, (x / (Real.sqrt 2 : ℂ) - y / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = (x - y) / 2 := by
      intro x y; rw [← sub_div, div_div, ← sq, hsq]
    rw [h]; congr 1
    · funext j c; simp only [List.mem_finRange, ite_true]
      dsimp only [kicked, postAmp, diffBit, basisAmp]
      cases f (uCut j) <;> cases f (vCut j) <;> cases c <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, Bool.xor_false,
          Bool.xor_true, Bool.xor_self, Bool.not_false, hadd2, hsub2] <;> norm_num
    · funext j c; simp only [List.mem_finRange, ite_true, minusAmp, basisAmp]
      cases c <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
          ite_true, ite_false, hadd2, hsub2] <;> norm_num
  -- Express `prodState a d postAmp (fun _ => basisAmp false) false` as `phase • single b₀ 1`.
  let phase : ℂ := ∏ j : Fin m, if f (uCut j) then -1 else 1
  have hphase_norm : ‖phase‖ = 1 := by
    rw [norm_prod]; apply Finset.prod_eq_one; intro j _; split <;> simp
  let targetBits : Bits (deutschWires a d) := fun w =>
    if h : ∃ j : Fin m, dCtrl' a d j = w then diffBit h.choose else false
  have hpost_single : prodState a d postAmp (fun _ => basisAmp false) false =
      phase • EuclideanSpace.single targetBits 1 := by
    apply PiLp.ext; intro b
    simp only [prodState, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    by_cases hb : b = targetBits
    · subst hb
      have ha0 : ∀ j k, targetBits (dAddr' a d j k) = false := fun j k => by
        dsimp only [targetBits]; rw [dite_eq_right]
        rintro ⟨u, h⟩; have := congrArg Fin.val h
        dsimp [dCtrl', dAddr'] at this; have := (finProdFinEquiv (j, k)).isLt; omega
      have ho0 : targetBits (dOut' a d) = false := by
        dsimp only [targetBits]; rw [dite_eq_right]
        rintro ⟨u, h⟩; have := congrArg Fin.val h
        dsimp [dCtrl', dOut'] at this; have := u.isLt; omega
      have ht0 : ∀ j, targetBits (dTgt' a d j) = false := fun j => by
        dsimp only [targetBits]; rw [dite_eq_right]
        rintro ⟨u, h⟩; have := congrArg Fin.val h
        dsimp [dCtrl', dTgt'] at this; have := j.isLt; omega
      have hc0 : ∀ j, targetBits (dCtrl' a d j) = diffBit j := fun j => by
        have hex : ∃ u : Fin m, dCtrl' a d u = dCtrl' a d j := ⟨j, rfl⟩
        simp only [targetBits, dite_eq_left hex, dCtrl_inj a d hex.choose_spec]
      simp only [ha0, ho0, implies_true, and_self, ite_true, ht0, hc0, postAmp, basisAmp, mul_one,
        Finset.prod_const_one, phase]; rfl
    · rw [ite_eq_right hb, mul_zero]
      by_cases hc : (∀ j k, b (dAddr' a d j k) = false) ∧ b (dOut' a d) = false
      · rw [ite_eq_left hc]
        have hex : ∃ i : Fin (deutschWires a d), b i ≠ targetBits i := by
          by_contra! hall; exact hb (funext hall)
        obtain ⟨i, hi⟩ := hex
        have hilt : i.val < m * d + m + m + 1 := by have := i.isLt; dsimp [m, deutschWires] at this ⊢; omega
        by_cases h1 : i.val < m * d
        · let p := finProdFinEquiv.symm ⟨i.val, h1⟩
          have heq : i = dAddr' a d p.1 p.2 := Fin.ext (by
            have hp := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i.val, h1⟩)
            simpa [dAddr', p] using hp.symm)
          rw [heq, hc.1] at hi
          exact absurd (by dsimp only [targetBits]; rw [dite_eq_right]; rintro ⟨u, h⟩; have := congrArg Fin.val h; dsimp [dCtrl', dAddr'] at this; have := (finProdFinEquiv (p.1, p.2)).isLt; omega) hi
        · by_cases h2 : i.val < m * d + m
          · let j : Fin m := ⟨i.val - m * d, by omega⟩
            have heq : i = dTgt' a d j := Fin.ext (by change i.val = m * d + (i.val - m * d); omega)
            have ht0 : targetBits (dTgt' a d j) = false := by
              dsimp only [targetBits]; rw [dite_eq_right]
              rintro ⟨u, h⟩; have := congrArg Fin.val h; dsimp [dCtrl', dTgt'] at this; have := j.isLt; omega
            rw [heq, ht0] at hi
            have h0 : (∏ x : Fin m, basisAmp false (b (dTgt' a d x))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by simp [basisAmp, hi])
            rw [h0, mul_zero]
          · by_cases h3 : i.val < m * d + m + m
            · let j : Fin m := ⟨i.val - (m * d + m), by omega⟩
              have heq : i = dCtrl' a d j := Fin.ext (by change i.val = m * d + m + (i.val - (m * d + m)); omega)
              have hc0 : targetBits (dCtrl' a d j) = diffBit j := by
                have hx : ∃ u : Fin m, dCtrl' a d u = dCtrl' a d j := ⟨j, rfl⟩
                simp only [targetBits, dite_eq_left hx, dCtrl_inj a d hx.choose_spec]
              rw [heq, hc0] at hi
              rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [postAmp, basisAmp, hi]), zero_mul]
            · have heq : i = dOut' a d := Fin.ext (by change i.val = m * d + m + m; omega)
              rw [heq, hc.2] at hi
              exact absurd (by dsimp only [targetBits]; rw [dite_eq_right]; rintro ⟨u, h⟩; have := congrArg Fin.val h; dsimp [dCtrl', dOut'] at this; have := u.isLt; omega) hi
      · rw [ite_eq_right hc]
  -- Parity accumulation on `out`.
  let ans := (List.finRange m).foldr (fun j acc => Bool.xor (diffBit j) acc) false
  have hparity : eval ((List.finRange m).map fun j =>
      mkCNOT (dCtrl' a d j) (dOut' a d) (fun h => by
        have := congrArg Fin.val h; dsimp [dCtrl', dOut'] at this; have := j.isLt; omega))
      (phase • EuclideanSpace.single targetBits 1) =
      phase • EuclideanSpace.single (Function.update targetBits (dOut' a d) ans) 1 := by
    have hco : ∀ j : Fin m, dCtrl' a d j ≠ dOut' a d := fun j h => by
      have := congrArg Fin.val h; dsimp [dCtrl', dOut'] at this; have := j.isLt; omega
    have hact : ∀ (js : List (Fin m)),
        ActsAs (js.map fun j => mkCNOT (dCtrl' a d j) (dOut' a d) (hco j)) (fun _ => True)
          (fun b => Function.update b (dOut' a d)
            (js.foldr (fun j acc => Bool.xor (b (dCtrl' a d j)) acc) (b (dOut' a d)))) := by
      intro js; induction js with
      | nil => exact actsAs_congr (actsAs_nil _) (fun b _ => by simp)
      | cons j rest ih =>
        simp only [List.map_cons]
        have hc := actsAs_mkCNOT (dCtrl' a d j) (dOut' a d) (hco j) (fun _ => True) (fun _ _ => trivial)
        refine actsAs_congr (by simpa [List.singleton_append] using actsAs_append hc ih (fun _ _ => trivial))
          (fun b _ => ?_)
        have hne : dCtrl' a d j ≠ dOut' a d := fun h => by
          have := congrArg Fin.val h; dsimp [dCtrl', dOut'] at this; have := j.isLt; omega
        simp only [Function.comp_apply, cnotFlip, flipBit, Function.update_of_ne hne,
          Function.update_self, Function.update_idem, List.foldr_cons]
        cases b (dCtrl' a d j) <;> simp
    apply PiLp.ext; intro b
    rw [hact (List.finRange m) _ (fun _ h => (h trivial).elim) b]
    simp only [decide_true, ite_true, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    have hiff : Function.update b (dOut' a d)
        ((List.finRange m).foldr (fun j acc => Bool.xor (b (dCtrl' a d j)) acc) (b (dOut' a d))) = targetBits ↔
        b = Function.update targetBits (dOut' a d) ans := by
      have ho0 : targetBits (dOut' a d) = false := by
        dsimp only [targetBits]; rw [dite_eq_right]
        rintro ⟨u, h⟩; have := congrArg Fin.val h; dsimp [dCtrl', dOut'] at this; have := u.isLt; omega
      have hc0 : ∀ j, targetBits (dCtrl' a d j) = diffBit j := fun j => by
        have hx : ∃ u : Fin m, dCtrl' a d u = dCtrl' a d j := ⟨j, rfl⟩
        simp only [targetBits, dite_eq_left hx, dCtrl_inj a d hx.choose_spec]
      have hne : ∀ j, dCtrl' a d j ≠ dOut' a d := fun j h => by
        have := congrArg Fin.val h; dsimp [dCtrl', dOut'] at this; have := j.isLt; omega
      have hfold_eq : ∀ (x : Bits (deutschWires a d)), (∀ j, x (dCtrl' a d j) = diffBit j) →
          ∀ (init : Bool), (List.finRange m).foldr (fun j acc => Bool.xor (x (dCtrl' a d j)) acc) init =
            Bool.xor ans init := by
        intro x hx init
        have hg : ∀ (js : List (Fin m)), js.foldr (fun j acc => Bool.xor (x (dCtrl' a d j)) acc) init =
            Bool.xor (js.foldr (fun j acc => Bool.xor (diffBit j) acc) false) init := by
          intro js; induction js with
          | nil => simp
          | cons j rs ihr => simp only [List.foldr_cons, hx j, ihr, Bool.xor_assoc]
        exact hg _
      constructor
      · intro h
        have hctrl : ∀ j, b (dCtrl' a d j) = diffBit j := fun j => by
          have := congrFun h (dCtrl' a d j); rwa [Function.update_of_ne (hne j), hc0] at this
        funext i; by_cases hi : i = dOut' a d
        · subst hi
          have ho := congrFun h (dOut' a d)
          rw [Function.update_self, hfold_eq b hctrl, ho0] at ho
          rw [Function.update_self]
          revert ho; generalize ans = x; generalize b (dOut' a d) = y; cases x <;> cases y <;> decide
        · rw [Function.update_of_ne hi, ← congrFun h i, Function.update_of_ne hi]
      · intro h; subst h
        have hctrl : ∀ j, Function.update targetBits (dOut' a d) ans (dCtrl' a d j) = diffBit j := fun j => by
          rw [Function.update_of_ne (hne j), hc0]
        rw [hfold_eq _ hctrl, Function.update_self, Bool.xor_self, Function.update_idem, ← ho0,
          Function.update_eq_self]
    by_cases hb : b = Function.update targetBits (dOut' a d) ans
    · rw [ite_eq_left hb, ite_eq_left (hiff.mpr hb)]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb (hiff.mp h))]
  -- Combine all steps.
  have hfinal_state : (deutschProgram a d).state f =
      phase • EuclideanSpace.single (Function.update targetBits (dOut' a d) ans) 1 := by
    have hco : ∀ j : Fin m, dCtrl' a d j ≠ dOut' a d := fun j h => by
      have := congrArg Fin.val h; dsimp [dCtrl', dOut'] at this; have := j.isLt; omega
    change eval (((deutschPairAddrGates a d).reverse ++
        ((List.finRange m).flatMap fun j => [mkH (dCtrl' a d j), mkH (dTgt' a d j), mkX (dTgt' a d j)])) ++
        ((List.finRange m).map fun j => mkCNOT (dCtrl' a d j) (dOut' a d) (hco j)))
      (stage.applyOracle f (eval (((List.finRange m).flatMap fun j =>
          [mkH (dCtrl' a d j), mkX (dTgt' a d j), mkH (dTgt' a d j)]) ++ deutschPairAddrGates a d)
        (EuclideanSpace.single (fun _ => false) 1))) = _
    rw [eval_append, eval_append, eval_append, hprep_init, horacle_eq,
      elementary_eval_reverse, hfin_fold, hpost_single, hparity]
  unfold GateQueryProgram.successProb
  rw [hfinal_state]
  change eventProbability (fun bits => (deutschProgram a d).read bits = ans) _ = 1
  classical
  unfold eventProbability
  set finB := Function.update targetBits (dOut' a d) ans
  rw [Finset.sum_eq_single finB]
  · have hread : (deutschProgram a d).read finB = ans := by
      change Function.update targetBits (dOut' a d) ans (dOut' a d) = ans
      exact Function.update_self _ _ _
    simp only [hread, ite_true, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      mul_one, hphase_norm, one_pow]
  · intro b _ hne
    simp [EuclideanSpace.single, hne]
  · intro ha; exact (ha (Finset.mem_univ _)).elim

/-- UQ4 (compiled exact upper bound): `deutschProgram a d` solves `OP_a` with probability `1`
on every rank `i : Fin (a + 1)` whenever `a + 2 ≤ 2 ^ d`. -/
theorem deutschProgram_ordered_exact (a d : Nat) (hd : a + 2 ≤ 2 ^ d) (i : Fin (a + 1)) :
    (deutschProgram a d).successProb (thresholdAnswer i) (parityLabel i) = 1 := by
  exact (xor_pair_diffs a i) ▸ deutschProgram_exact a d hd (thresholdAnswer i)

/-- UQ4 (exact iff in `elementaryLib`): exact single-batch `OP_a` is achievable over
`elementaryLib` with width `m` (assuming `m ≥ ⌈a/2⌉` and `a + 2 ≤ 2^d`) iff `(a + 1) / 2 ≤ m`. -/
theorem uq4_elementary_exact_iff (a : Nat) :
    GateAchieves elementaryLib (thresholdAnswer (a := a)) parityLabel (fun _ => (a + 1) / 2) 1 1 ∧
    ∀ {G : Type} (lib : Library G) (m : Nat),
      GateAchieves lib (thresholdAnswer (a := a)) parityLabel (fun _ => m) 1 1 → (a + 1) / 2 ≤ m := by
  refine ⟨⟨deutschWires a (Nat.clog 2 (a + 2)), deutschProgram a (Nat.clog 2 (a + 2)), rfl,
    fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; rfl,
    fun i => (deutschProgram_ordered_exact a (Nat.clog 2 (a + 2))
      (Nat.le_pow_clog (by decide) (a + 2)) i).ge⟩, ?_⟩
  rintro G lib m ⟨wires, p, hr, hw, hs⟩
  exact uq4_gate_exact_lower p hr (hw 0 Nat.zero_lt_one) hs

end DeutschProofs

section ClassicalProofs

/-- Bridge: any `ClassicalBitSchedule (Fin (a + 2)) width r` becomes a `ClassicalSchedule`. -/
def ClassicalSchedule.ofBitSchedule {a r : Nat} {width : Nat → Nat}
    (S : ClassicalBitSchedule (Fin (a + 2)) width r) : ClassicalSchedule a width r :=
  ⟨S.ask, S.output⟩

/-- Bridge: any `ClassicalSchedule` becomes a `ClassicalBitSchedule (Fin (a + 2)) width r`. -/
def ClassicalSchedule.toBitSchedule {a r : Nat} {width : Nat → Nat}
    (S : ClassicalSchedule a width r) : ClassicalBitSchedule (Fin (a + 2)) width r :=
  ⟨S.ask, S.output⟩

private theorem widthOffset_eq_sum (width : Nat → Nat) (r : Nat) :
    widthOffset width r = ∑ t ∈ Finset.range r, width t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [widthOffset, ih, Finset.sum_range_succ]

private theorem widthOffset_mono' (width : Nat → Nat) {s t : Nat} (h : s ≤ t) :
    widthOffset width s ≤ widthOffset width t := by
  rw [widthOffset_eq_sum, widthOffset_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem le_maxWidthPrefix' (width : Nat → Nat) {t r : Nat} (h : t < r) :
    width t ≤ maxWidthPrefix width r := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [maxWidthPrefix]
    by_cases ht : t = r
    · subst ht; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private def cHist' {width : Nat → Nat} {r d : Nat} (i : Nat) (hi : i < widthOffset width r) :
    Fin (classicalWires width r d) := ⟨i, by unfold classicalWires; omega⟩

private def cAddr' {width : Nat → Nat} {r d : Nat} (i : Nat) (hi : i < maxWidthPrefix width r * d) :
    Fin (classicalWires width r d) := ⟨widthOffset width r + i, by unfold classicalWires; omega⟩

private def cAnc' {width : Nat → Nat} {r d : Nat} : List (Fin (classicalWires width r d)) :=
  List.ofFn fun i : Fin (widthOffset width r) =>
    ⟨widthOffset width r + maxWidthPrefix width r * d + i.val, by have := i.isLt; unfold classicalWires; omega⟩

private def cOut' {width : Nat → Nat} {r d : Nat} : Fin (classicalWires width r d) :=
  ⟨2 * widthOffset width r + maxWidthPrefix width r * d, by unfold classicalWires; omega⟩

private noncomputable def packState {width : Nat → Nat} {r d : Nat}
    (hist : ResponseHistory width r) (outBit : Bool) : Bits (classicalWires width r d) := fun w =>
  if w.val < widthOffset width r then
    if hex : ∃ (t : Fin r) (j : Fin (width t.val)), widthOffset width t.val + j.val = w.val then
      hist hex.choose hex.choose_spec.choose
    else false
  else if w = cOut' then outBit else false

private theorem widthOffset_slot_unique (width : Nat → Nat) {r : Nat}
    {t₁ t₂ : Fin r} {j₁ : Fin (width t₁.val)} {j₂ : Fin (width t₂.val)}
    (h : widthOffset width t₁.val + j₁.val = widthOffset width t₂.val + j₂.val) :
    t₁ = t₂ ∧ j₁.val = j₂.val := by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have hm := widthOffset_mono' width (Nat.succ_le_of_lt hlt)
    simp only [widthOffset] at hm; omega
  · subst heq; exact ⟨rfl, by omega⟩
  · have hm := widthOffset_mono' width (Nat.succ_le_of_lt hgt)
    simp only [widthOffset] at hm; omega

private theorem packState_slot {width : Nat → Nat} {r d : Nat}
    (hist : ResponseHistory width r) (outBit : Bool) (t : Fin r) (j : Fin (width t.val))
    (hlt : widthOffset width t.val + j.val < widthOffset width r) :
    packState (d := d) hist outBit (cHist' _ hlt) = hist t j := by
  have hex : ∃ (u : Fin r) (k : Fin (width u.val)), widthOffset width u.val + k.val = widthOffset width t.val + j.val :=
    ⟨t, j, rfl⟩
  dsimp only [packState]
  split_ifs with h1 h2
  · obtain ⟨ht, hj⟩ := widthOffset_slot_unique width h2.choose_spec.choose_spec
    have hcast : ∀ {u v : Fin r} {a : Fin (width u.val)} {b : Fin (width v.val)},
        u = v → a.val = b.val → hist u a = hist v b := by
      rintro u _ a b rfl hab; exact congrArg (hist u) (Fin.ext hab)
    exact hcast ht hj
  · exact absurd hex h2
  · exact absurd hlt h1
  · exact absurd hlt h1

private theorem packState_addr {width : Nat → Nat} {r d : Nat}
    (hist : ResponseHistory width r) (outBit : Bool) (i : Nat) (hi : i < maxWidthPrefix width r * d) :
    packState (d := d) hist outBit (cAddr' i hi) = false := by
  have h1 : ¬ (cAddr' (width := width) (r := r) (d := d) i hi).val < widthOffset width r := by
    dsimp [cAddr']; omega
  have h2 : cAddr' (width := width) (r := r) (d := d) i hi ≠ cOut' := fun h => by
    have := congrArg Fin.val h; dsimp [cAddr', cOut'] at this; omega
  simp [packState, h1, h2]

private theorem packState_anc {width : Nat → Nat} {r d : Nat}
    (hist : ResponseHistory width r) (outBit : Bool) :
    CleanAnc cAnc' (packState (d := d) hist outBit) := by
  intro a ha; simp only [cAnc', List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩
  have h1 : ¬ widthOffset width r + maxWidthPrefix width r * d + i.val < widthOffset width r := by omega
  have h2 : (⟨widthOffset width r + maxWidthPrefix width r * d + i.val,
      by have := i.isLt; unfold classicalWires; omega⟩ : Fin (classicalWires width r d)) ≠ cOut' :=
    fun h => by have := congrArg Fin.val h; dsimp [cOut'] at this; have := i.isLt; omega
  simp [packState, h1, h2]

private theorem packState_out {width : Nat → Nat} {r d : Nat}
    (hist : ResponseHistory width r) (outBit : Bool) :
    packState (d := d) hist outBit cOut' = outBit := by
  have h1 : ¬ (cOut' (width := width) (r := r) (d := d)).val < widthOffset width r := by
    dsimp [cOut']; omega
  simp [packState, h1]

private theorem packState_zero {width : Nat → Nat} {r d : Nat} :
    packState (width := width) (r := r) (d := d) (fun _ _ => false) false = fun _ => false := by
  funext w; unfold packState; split <;> [split <;> rfl; split <;> rfl]

/-- Compile-time exactness and resource bounds for `compileClassicalSchedule`. -/
theorem compileClassicalSchedule_spec {a r : Nat} {width : Nat → Nat}
    (S : ClassicalSchedule a width r) (d : Nat) (hd : a + 2 ≤ 2 ^ d)
    (f : Fin (a + 2) → Bool) :
    let p := compileClassicalSchedule S d
    let M := ∑ t ∈ Finset.range r, width t
    p.rounds = r ∧
    (∀ t < r, p.widthAt t = width t) ∧
    p.totalQueries = M ∧
    p.totalWires = 2 * M + maxWidthPrefix width r * d + 1 ∧
    p.gateCount ≤ (2 * M * d + 1) * (2 ^ M * (4 * M + 1)) ∧
    UsesOnlyClassical p.prepare ∧
    (∀ s ∈ p.stages, UsesOnlyClassical s.gates) ∧
    p.successProb f (S.toBitSchedule.eval f) = 1 := by
  have hM : widthOffset width r = ∑ t ∈ Finset.range r, width t := widthOffset_eq_sum width r
  have hand : (cAnc' (width := width) (r := r) (d := d)).Nodup := by
    rw [cAnc', List.nodup_ofFn]; intro i j h
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  let rGates (t : Fin r) : List (Call elementaryLib (classicalWires width r d)) :=
    lookupGates
      (fun i : Fin (widthOffset width t.val) => cHist' i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le)))
      (fun flat : Fin (width t.val * d) => cAddr' flat.val (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))))
      cAnc'
      (fun bits flat =>
        let pair := finProdFinEquiv.symm flat
        binaryTranscript d (S.ask t (unpackPast width t bits) pair.1).val pair.2)
  let fGates : List (Call elementaryLib (classicalWires width r d)) :=
    truthTableGates (fun i : Fin (widthOffset width r) => cHist' i.val i.isLt)
      cOut' cAnc' (fun bits => S.output (unpackHistory width r bits))
  have hrGates_spec (t : Fin r) :
      (rGates t).length ≤ width t.val * d * (2 ^ widthOffset width r * (4 * widthOffset width r + 1)) ∧
      UsesOnlyClassical (rGates t) ∧
      ∀ hist : ResponseHistory width r,
        eval (rGates t) (EuclideanSpace.single (packState hist false) 1) =
          EuclideanSpace.single (fun w =>
            if h : ∃ flat : Fin (width t.val * d),
                cAddr' flat.val (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) = w then
              let pair := finProdFinEquiv.symm h.choose
              binaryTranscript d (S.ask t (fun u => hist u.val) pair.1).val pair.2
            else packState hist false w) 1 := by
    have hinj_i : Function.Injective (fun i : Fin (widthOffset width t.val) =>
        cHist' (width := width) (r := r) (d := d) i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le))) :=
      fun i j h => by
        have hv := congrArg (Fin.val (n := classicalWires width r d)) h; dsimp [cHist'] at hv; exact Fin.ext hv
    have hinj_o : Function.Injective (fun flat : Fin (width t.val * d) =>
        cAddr' (width := width) (r := r) (d := d) flat.val
          (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt)))) :=
      fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [cAddr'] at this; omega)
    have hio : ∀ (i : Fin (widthOffset width t.val)) (j : Fin (width t.val * d)),
        cHist' (width := width) (r := r) (d := d) i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le)) ≠
        cAddr' (width := width) (r := r) (d := d) j.val (lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) :=
      fun i _ h => by have := congrArg Fin.val h; dsimp [cHist', cAddr'] at this; have := i.isLt
                      have := widthOffset_mono' width t.isLt.le; omega
    have hoa : ∀ j : Fin (width t.val * d), cAddr' (width := width) (r := r) (d := d) j.val
        (lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) ∉ cAnc' := by
      intro j h; simp only [cAnc', List.mem_ofFn] at h; rcases h with ⟨i, hi⟩
      have := congrArg Fin.val hi; dsimp [cAddr'] at this
      have := lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt)); omega
    have hia : ∀ i : Fin (widthOffset width t.val),
        cHist' (width := width) (r := r) (d := d) i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le)) ∉ cAnc' := by
      intro i h; simp only [cAnc', List.mem_ofFn] at h; rcases h with ⟨j, hj⟩
      have := congrArg Fin.val hj; dsimp [cHist'] at this; have := i.isLt
      have := widthOffset_mono' width t.isLt.le; omega
    have hlen : widthOffset width t.val ≤ (cAnc' (width := width) (r := r) (d := d)).length + 2 := by
      simp only [cAnc', List.length_ofFn]; have := widthOffset_mono' width t.isLt.le; omega
    obtain ⟨hact, hgl, hcls⟩ := lookupGates_spec _ _ cAnc' _ hinj_i hinj_o hio hand hoa hia hlen
    refine ⟨hgl.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (widthOffset_mono' width t.isLt.le))
      (by have := widthOffset_mono' width t.isLt.le; omega))), hcls, fun hist => ?_⟩
    set loaded : Bits (classicalWires width r d) := fun w =>
      if h : ∃ flat : Fin (width t.val * d),
          cAddr' flat.val (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) = w then
        let pair := finProdFinEquiv.symm h.choose
        binaryTranscript d (S.ask t (fun u => hist u.val) pair.1).val pair.2
      else packState hist false w
    have hclean_ps : CleanAnc cAnc' (packState (d := d) hist false) := packState_anc hist false
    classical
    apply PiLp.ext; intro b
    rw [hact _ (fun c hc => by
      simp only [EuclideanSpace.single, PiLp.single_apply]
      rw [ite_eq_right (fun h : c = packState hist false => hc (h ▸ hclean_ps))]) b]
    by_cases hbc : CleanAnc cAnc' b
    · rw [ite_eq_left (decide_eq_true hbc)]
      simp only [EuclideanSpace.single, PiLp.single_apply]
      have hiff : (fun w => if h : ∃ j : Fin (width t.val * d),
            cAddr' j.val (lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) = w then
            Bool.xor (b w) (binaryTranscript d (S.ask t (unpackPast width t (b ∘ fun i => cHist' i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le)))) (finProdFinEquiv.symm h.choose).1).val
              (finProdFinEquiv.symm h.choose).2) else b w) = packState hist false ↔ b = loaded := by
        constructor
        · intro h
          have hpast : unpackPast width t (fun i => b (cHist' i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le)))) =
              fun u : {u : Fin r // u < t} => hist u.val := by
            funext u j
            have hu := widthOffset_mono' width u.property
            have hw := congrFun h (cHist' (widthOffset width u.val.val + j.val)
              (lt_of_lt_of_le (by simp [widthOffset] at hu; omega) (widthOffset_mono' width t.isLt.le)))
            rw [dite_eq_right (by rintro ⟨k, hk⟩; exact hio ⟨_, by simp [widthOffset] at hu; omega⟩ k hk.symm),
              packState_slot] at hw
            exact hw
          funext w
          have hw := congrFun h w
          by_cases hex : ∃ flat : Fin (width t.val * d),
              cAddr' flat.val (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) = w
          · have hps0 : packState hist false w = false := by
              rw [← hex.choose_spec]; exact packState_addr hist false _ _
            rw [dite_eq_left hex, hps0] at hw
            dsimp only [loaded]; rw [dite_eq_left hex]
            have hp : unpackPast width t (b ∘ fun i => cHist' i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le))) =
                fun u : {u : Fin r // u < t} => hist u.val := hpast
            rw [hp] at hw
            revert hw
            generalize b w = x
            generalize binaryTranscript d (S.ask t (fun u : {u : Fin r // u < t} => hist u.val) (finProdFinEquiv.symm hex.choose).1).val (finProdFinEquiv.symm hex.choose).2 = y
            cases x <;> cases y <;> decide
          · rw [dite_eq_right hex] at hw
            dsimp only [loaded]; rw [dite_eq_right hex, hw]
        · intro h; subst h
          have hpast : unpackPast width t (fun i => loaded (cHist' i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le)))) =
              fun u : {u : Fin r // u < t} => hist u.val := by
            funext u j
            have hu := widthOffset_mono' width u.property
            dsimp only [unpackPast, loaded]
            rw [dite_eq_right (by rintro ⟨k, hk⟩; exact hio ⟨_, by simp [widthOffset] at hu; omega⟩ k hk.symm)]
            exact packState_slot hist false u.val j _
          funext w
          by_cases hex : ∃ flat : Fin (width t.val * d),
              cAddr' flat.val (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) = w
          · have hps0 : packState hist false w = false := by
              rw [← hex.choose_spec]; exact packState_addr hist false _ _
            rw [dite_eq_left hex, hps0]
            dsimp only [loaded]; rw [dite_eq_left hex]
            have hp : unpackPast width t (loaded ∘ fun i => cHist' i.val (lt_of_lt_of_le i.isLt (widthOffset_mono' width t.isLt.le))) =
                fun u : {u : Fin r // u < t} => hist u.val := hpast
            rw [hp]; exact Bool.xor_self _
          · rw [dite_eq_right hex]; dsimp only [loaded]; rw [dite_eq_right hex]
      by_cases hb : b = loaded
      · rw [ite_eq_left hb, ite_eq_left (hiff.mpr hb)]
      · rw [ite_eq_right hb, ite_eq_right (fun h => hb (hiff.mp h))]
    · rw [ite_eq_right (by simp [hbc])]
      simp only [EuclideanSpace.single, PiLp.single_apply]
      rw [ite_eq_right (fun h => hbc (fun a ha => by
        rw [h]; dsimp only [loaded]
        rw [dite_eq_right (by rintro ⟨j, hj⟩; exact hoa j (hj ▸ ha))]
        exact hclean_ps a ha))]
  have hfGates_spec : fGates.length ≤ 2 ^ widthOffset width r * (4 * widthOffset width r + 1) ∧
      UsesOnlyClassical fGates ∧
      ∀ hist : ResponseHistory width r,
        eval fGates (EuclideanSpace.single (packState hist false) 1) =
          EuclideanSpace.single (packState hist (S.output hist)) 1 := by
    have hinj : Function.Injective (fun i : Fin (widthOffset width r) => cHist' (width := width) (r := r) (d := d) i.val i.isLt) :=
      fun i j h => by
        have hv := congrArg (Fin.val (n := classicalWires width r d)) h; dsimp [cHist'] at hv; exact Fin.ext hv
    have ht : ∀ i : Fin (widthOffset width r), cHist' (width := width) (r := r) (d := d) i.val i.isLt ≠ cOut' := fun i h => by
      have := congrArg Fin.val h; dsimp [cHist', cOut'] at this; have := i.isLt; omega
    have hta : cOut' (width := width) (r := r) (d := d) ∉ cAnc' := by
      intro h; simp only [cAnc', List.mem_ofFn] at h; rcases h with ⟨i, hi⟩
      have := congrArg Fin.val hi; dsimp [cOut'] at this; have := i.isLt; omega
    have hia : ∀ i : Fin (widthOffset width r),
        cHist' (width := width) (r := r) (d := d) i.val i.isLt ∉ cAnc' := by
      intro i h; simp only [cAnc', List.mem_ofFn] at h; rcases h with ⟨j, hj⟩
      have := congrArg Fin.val hj; dsimp [cHist'] at this; have := i.isLt; omega
    have hlen : widthOffset width r ≤ (cAnc' (width := width) (r := r) (d := d)).length + 2 := by simp [cAnc']
    obtain ⟨hact, hgl, hcls⟩ := truthTableGates_spec _ cOut' cAnc' _ hinj ht hand hta hia hlen
    refine ⟨hgl, hcls, fun hist => ?_⟩
    have hclean_ps := packState_anc (d := d) hist false
    have hunpack : ∀ c : Bits (classicalWires width r d),
        (∀ i : Fin (widthOffset width r), c (cHist' i.val i.isLt) = packState (d := d) hist false (cHist' i.val i.isLt)) →
        unpackHistory width r (c ∘ fun i => cHist' i.val i.isLt) = hist := by
      intro c hc; funext t j; dsimp only [unpackHistory, Function.comp_apply]
      have hlt : widthOffset width t.val + j.val < widthOffset width r := by
        have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega
      exact (hc ⟨widthOffset width t.val + j.val, hlt⟩).trans (packState_slot hist false t j hlt)
    classical
    apply PiLp.ext; intro b
    rw [hact _ (fun c hc => by
      simp only [EuclideanSpace.single, PiLp.single_apply]
      rw [ite_eq_right (fun h : c = packState hist false => hc (h ▸ hclean_ps))]) b]
    by_cases hbc : CleanAnc cAnc' b
    · rw [ite_eq_left (decide_eq_true hbc)]
      simp only [EuclideanSpace.single, PiLp.single_apply]
      have hiff : condFlip (fun c => S.output (unpackHistory width r (c ∘ fun i => cHist' i.val i.isLt))) cOut' b =
          packState hist false ↔ b = packState hist (S.output hist) := by
        constructor
        · intro h
          have hc : ∀ i : Fin (widthOffset width r),
              b (cHist' i.val i.isLt) = packState (d := d) hist false (cHist' i.val i.isLt) := fun i => by
            have := congrFun h (cHist' i.val i.isLt); dsimp [condFlip] at this
            split at this <;> simpa [flipBit, ht i] using this
          simp only [condFlip, hunpack b hc] at h
          funext w; by_cases hw : w = cOut'
          · subst hw; rw [packState_out]
            have ho := congrFun h cOut'; rw [packState_out] at ho
            cases hx : S.output hist <;> cases hy : b cOut' <;> simp_all [flipBit]
          · have h1 := congrFun h w
            have h2 : packState hist false w = packState hist (S.output hist) w := by
              unfold packState; split <;> [rfl; simp]
            rw [← h2]; split at h1 <;> simpa [flipBit, hw] using h1
        · intro h; subst h
          have hc : ∀ i : Fin (widthOffset width r),
              packState (d := d) hist (S.output hist) (cHist' i.val i.isLt) =
              packState (d := d) hist false (cHist' i.val i.isLt) := fun i => by simp [packState, cHist', i.isLt]
          simp only [condFlip, hunpack _ hc]
          funext w; by_cases hw : w = cOut'
          · subst hw; cases S.output hist <;> simp [flipBit, packState_out]
          · have h2 : packState hist (S.output hist) w = packState hist false w := by
              unfold packState; split <;> [rfl; simp]
            split <;> simp [flipBit, hw, h2]
      by_cases hb : b = packState hist (S.output hist)
      · rw [ite_eq_left hb, ite_eq_left (hiff.mpr hb)]
      · rw [ite_eq_right hb, ite_eq_right (fun h => hb (hiff.mp h))]
    · rw [ite_eq_right (by simp [hbc])]
      simp only [EuclideanSpace.single, PiLp.single_apply]
      rw [ite_eq_right (fun h : b = packState hist (S.output hist) => hbc (h ▸ packState_anc hist (S.output hist)))]
  -- Induction on `r`.
  cases r with
  | zero =>
    obtain ⟨hgl, hcls, hev⟩ := hfGates_spec
    simp only [widthOffset, pow_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hgl
    refine ⟨?_, ?_, ?_, ?_, ?_, hcls, by simp [compileClassicalSchedule], ?_⟩
    · rfl
    · intro t ht; omega
    · simp [compileClassicalSchedule, GateQueryProgram.totalQueries, GateQueryProgram.schedule]
    · simp [GateQueryProgram.totalWires, classicalWires, widthOffset, maxWidthPrefix]
    · change fGates.length ≤ (2 * 0 * d + 1) * (2 ^ 0 * (4 * 0 + 1))
      simpa using hgl
    · unfold GateQueryProgram.successProb GateQueryProgram.state GateQueryProgram.start
      simp only [runStages]
      change eventProbability _ (eval fGates (EuclideanSpace.single (fun _ => false) 1)) = 1
      rw [← packState_zero (width := width) (r := 0) (d := d), hev]
      classical
      unfold eventProbability
      rw [Finset.sum_eq_single (packState (fun _ _ => false) (S.output (fun _ _ => false)))]
      · have hread : (compileClassicalSchedule S d).read (packState (fun _ _ => false) (S.output (fun _ _ => false))) =
            S.output (fun _ _ => false) := by
          simp only [compileClassicalSchedule, GateQueryProgram.read, Option.map_some, Option.getD_some]
          exact packState_out (r := 0) (d := d) _ _
        have heval : S.toBitSchedule.eval f = S.output (fun _ _ => false) := by
          change S.output (S.toBitSchedule.history f 0) = _
          rfl
        simp [hread, heval, EuclideanSpace.single]
      · intro b _ hne; simp [EuclideanSpace.single, hne]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
  | succ r' =>
    let r := r' + 1
    let p := compileClassicalSchedule S d
    have hrounds : p.rounds = r := by simp [p, compileClassicalSchedule, GateQueryProgram.rounds, r]
    have hwidth : ∀ t < r, p.widthAt t = width t := fun t ht => by
      have ht' : t < r' + 1 := ht
      simp only [p, compileClassicalSchedule, GateQueryProgram.widthAt, List.getElem?_ofFn, ht',
        dite_true, Option.map_some, Option.getD_some]
      rfl
    have htq : p.totalQueries = ∑ t ∈ Finset.range r, width t := by
      rw [p.totalQueries_eq_sum, hrounds]
      exact Finset.sum_congr rfl fun t ht => hwidth t (Finset.mem_range.mp ht)
    -- Gate count: each `rGates t` appears twice (compute + reverse uncompute), plus `fGates` once.
    have hsum_gates : p.gateCount = 2 * (∑ t : Fin r, (rGates t).length) + fGates.length := by
      have hlist : ∀ (k : Nat) (hk : k ≤ r'),
          (rGates ⟨0, Nat.zero_lt_succ r'⟩).length +
            ((List.finRange (k + 1)).map fun i =>
              (rGates ⟨i.val, by omega⟩).length +
                if ht : i.val + 1 < r then (rGates ⟨i.val + 1, ht⟩).length else fGates.length).sum =
          2 * ((List.finRange (k + 1)).map fun i => (rGates ⟨i.val, by omega⟩).length).sum +
            (if ht : k + 1 < r then (rGates ⟨k + 1, ht⟩).length else fGates.length) := by
        intro k hk; induction k with
        | zero =>
          simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero]
          dsimp only [Fin.val_zero, Nat.zero_add]
          omega
        | succ k ih =>
          rw [List.finRange_succ_last (n := k + 1), List.map_append, List.sum_append,
            List.map_append, List.sum_append]
          have ih' := ih (by omega)
          have hlt : k + 1 < r := by omega
          simp only [hlt, dite_true, List.map_map, Function.comp_def, Fin.val_castSucc,
            List.map_singleton, List.sum_singleton, Fin.val_last] at ih' ⊢
          omega
      have hf := hlist r' le_rfl
      have hnr : ¬ r' + 1 < r := by omega
      simp only [hnr, dite_false] at hf
      have hgc_eq : p.gateCount = (rGates ⟨0, Nat.zero_lt_succ r'⟩).length +
          ((List.finRange r).map fun t : Fin r =>
            (rGates t).length +
              if ht : t.val + 1 < r then (rGates ⟨t.val + 1, ht⟩).length else fGates.length).sum := by
        simp only [p, compileClassicalSchedule, GateQueryProgram.gateCount, List.ofFn_eq_map, List.map_map, r]
        congr 1; apply congrArg List.sum; apply List.map_congr_left; intro t _
        dsimp only [Function.comp_apply, List.length_append, List.length_reverse]
        split <;> simp only [List.length_append, List.length_reverse] <;> rfl
      rw [hgc_eq, Fin.sum_univ_def]
      exact hf
    have hgc_le : p.gateCount ≤
        (2 * (∑ t ∈ Finset.range r, width t) * d + 1) *
          (2 ^ (∑ t ∈ Finset.range r, width t) * (4 * (∑ t ∈ Finset.range r, width t) + 1)) := by
      rw [hsum_gates, ← hM]
      set B := 2 ^ widthOffset width r * (4 * widthOffset width r + 1)
      have hs1 : (∑ t : Fin r, (rGates t).length) ≤ ∑ t : Fin r, width t.val * d * B :=
        Finset.sum_le_sum fun t _ => (hrGates_spec t).1
      have hs2 : (∑ t : Fin r, width t.val * d * B) = widthOffset width r * d * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range, hM]
      have hf1 : fGates.length ≤ B := hfGates_spec.1
      have htot : 2 * (∑ t : Fin r, (rGates t).length) + fGates.length ≤ 2 * (widthOffset width r * d * B) + B := by omega
      exact htot.trans_eq (by ring)
    -- Step-by-step execution on `S.toBitSchedule.history f`.
    let histAt (k : Nat) : ResponseHistory width r := S.toBitSchedule.history f k
    let loadedBits (t : Fin r) (hist : ResponseHistory width r) : Bits (classicalWires width r d) := fun w =>
      if h : ∃ flat : Fin (width t.val * d),
          cAddr' flat.val (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) = w then
        let pair := finProdFinEquiv.symm h.choose
        binaryTranscript d (S.ask t (fun u => hist u.val) pair.1).val pair.2
      else packState hist false w
    have hstage_oracle (t : Fin r) (hist : ResponseHistory width r) :
        let st := p.stages[t.val]'(by simp [p, compileClassicalSchedule, r, t.isLt])
        st.applyOracle f (EuclideanSpace.single (loadedBits t hist) 1) =
          eval (rGates t) (EuclideanSpace.single (packState (S.toBitSchedule.update f hist t) false) 1) := by
      intro st
      have hpast_eq : (fun u : {u : Fin r // u < t} => S.toBitSchedule.update f hist t u.val) =
          fun u : {u : Fin r // u < t} => hist u.val := by
        funext u
        have hne : u.val ≠ t := ne_of_lt u.property
        simp [ClassicalBitSchedule.update, hne]
      set upd := S.toBitSchedule.update f hist t
      rw [(hrGates_spec t).2.2]
      have hfit_t : width t.val * d + width t.val ≤ classicalWires width r d := by
        have := Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt)
        have := le_maxWidthPrefix' width t.isLt
        have := widthOffset_mono' width t.isLt; simp [widthOffset] at this
        unfold classicalWires; omega
      let slots : Fin (width t.val * d + width t.val) → Fin (classicalWires width r d) := fun i =>
        if hi : i.val < width t.val * d then
          cAddr' (width := width) (r := r) (d := d) i.val
            (lt_of_lt_of_le hi (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt)))
        else
          cHist' (width := width) (r := r) (d := d) (widthOffset width t.val + (i.val - width t.val * d))
            (by have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega)
      let lay : Layout (classicalWires width r d) := ⟨width t.val, d, hfit_t, placePerm slots⟩
      have hst_eq : st = ⟨lay, binaryCutDecode a d,
          (rGates t).reverse ++ if ht : t.val + 1 < r then rGates ⟨t.val + 1, ht⟩ else fGates⟩ := by
        simp only [st, p, compileClassicalSchedule, List.getElem_ofFn, lay, slots, rGates, fGates, r]
        split <;> rfl
      rw [hst_eq]
      apply PiLp.ext; intro b
      change EuclideanSpace.single (𝕜 := ℂ) (loadedBits t hist) 1
        (lay.basis.symm (batchFlip (f ∘ binaryCutDecode a d) (lay.basis b))) = _
      have hslots_inj : Function.Injective slots := by
        intro i j hij
        dsimp only [slots] at hij
        by_cases hi : i.val < width t.val * d <;> by_cases hj : j.val < width t.val * d
        · simp only [hi, hj, dite_true] at hij
          have := congrArg Fin.val hij; dsimp [cAddr'] at this; exact Fin.ext (by omega)
        · simp only [hi, hj, dite_true, dite_false] at hij
          have := congrArg Fin.val hij; dsimp [cAddr', cHist'] at this
          have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega
        · simp only [hi, hj, dite_true, dite_false] at hij
          have := congrArg Fin.val hij; dsimp [cAddr', cHist'] at this
          have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega
        · simp only [hi, hj, dite_false] at hij
          have := congrArg Fin.val hij; dsimp [cHist'] at this; exact Fin.ext (by omega)
      have hord_addr (lane : Fin (width t.val)) (k : Fin d) :
          lay.order ⟨(finProdFinEquiv (lane, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt ((Nat.le_add_right _ _).trans lay.fits)⟩ =
          cAddr' (finProdFinEquiv (lane, k)).val
            (lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) := by
        have h := placePerm_apply slots hfit_t hslots_inj ⟨(finProdFinEquiv (lane, k)).val, by
          have := (finProdFinEquiv (lane, k)).isLt; omega⟩
        have hlt := (finProdFinEquiv (lane, k)).isLt
        exact h.trans (by dsimp only [slots]; rw [dite_eq_left hlt])
      have hord_tgt (lane : Fin (width t.val)) :
          lay.order ⟨lay.width * lay.addressBits + lane.val,
            lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) lay.fits⟩ =
          cHist' (widthOffset width t.val + lane.val)
            (by have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega) := by
        have h := placePerm_apply slots hfit_t hslots_inj ⟨width t.val * d + lane.val, by omega⟩
        have hnot : ¬ width t.val * d + lane.val < width t.val * d := by omega
        simpa [lay, slots, hnot] using h
      have hflip_loaded : lay.basis.symm (batchFlip (f ∘ binaryCutDecode a d) (lay.basis (loadedBits t hist))) =
          loadedBits t upd := by
        apply lay.basis.injective; rw [Equiv.apply_symm_apply]
        refine Prod.ext (funext fun lane => funext fun k => ?_)
          (Prod.ext (funext fun lane => ?_) (funext fun s => ?_))
        · simp only [batchFlip, layout_basis_addr]
          let flat : Fin (width t.val * d) := finProdFinEquiv (lane, k)
          have hex : ∃ fl : Fin (width t.val * d),
              cAddr' (r := r) (d := d) fl.val (lt_of_lt_of_le fl.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) =
              lay.order ⟨(finProdFinEquiv (lane, k)).val, lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt (Nat.le_trans (Nat.le_add_right _ _) lay.fits)⟩ :=
            ⟨flat, (hord_addr lane k).symm⟩
          dsimp only [loadedBits]; rw [dite_eq_left hex, dite_eq_left hex]
          simp only [upd, ClassicalBitSchedule.update]
          congr 3; exact hpast_eq.symm
        · simp only [batchFlip, layout_basis_tgt]
          have hw_eq : lay.width = width t.val := rfl
          have ha_eq : lay.addressBits = d := rfl
          let ln' : Fin (width t.val) := ⟨lane.val, hw_eq ▸ lane.isLt⟩
          have htgt_eq : lay.order ⟨lay.width * lay.addressBits + lane.val,
              lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) lay.fits⟩ =
              cHist' (widthOffset width t.val + ln'.val)
                (by have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega) := by
            simpa [ln'] using hord_tgt ln'
          have hna : ∀ (c : ResponseHistory width r),
              loadedBits t c (cHist' (widthOffset width t.val + ln'.val)
                (by have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega)) = c t ln' := by
            intro c; dsimp only [loadedBits]
            rw [dite_eq_right]
            · exact packState_slot c false t ln' _
            · rintro ⟨fl, hfl⟩; have := congrArg Fin.val hfl
              dsimp [cAddr', cHist'] at this; have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega
          rw [htgt_eq, hna hist, hna upd]
          have hdec : binaryCutDecode a d (fun k : Fin d => loadedBits t hist
              (lay.order ⟨(finProdFinEquiv (lane, k)).val,
                lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt ((Nat.le_add_right _ _).trans lay.fits)⟩)) =
              S.ask t (fun u => hist u.val) ln' := by
            have hbits : (fun k : Fin d => loadedBits t hist
                (lay.order ⟨(finProdFinEquiv (lane, k)).val,
                  lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt ((Nat.le_add_right _ _).trans lay.fits)⟩)) =
                fun k => binaryTranscript d (S.ask t (fun u => hist u.val) ln').val k := by
              funext k
              let fl : Fin (width t.val * d) := finProdFinEquiv (lane, k)
              have h1 := hord_addr lane k
              dsimp only [loadedBits]
              have hex : ∃ f0 : Fin (width t.val * d), cAddr' (r := r) (d := d) f0.val
                  (lt_of_lt_of_le f0.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) =
                  lay.order ⟨(finProdFinEquiv (lane, k)).val,
                    lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt ((Nat.le_add_right _ _).trans lay.fits)⟩ :=
                ⟨fl, h1.symm⟩
              rw [dite_eq_left hex]
              have hf0 : hex.choose = fl := Fin.ext (by
                have := congrArg Fin.val (hex.choose_spec.trans h1)
                dsimp [cAddr'] at this; exact Nat.add_left_cancel this)
              rw [hf0]; simp [fl, ln']
            apply Fin.ext
            rw [hbits]
            simp only [binaryCutDecode, binaryValue_encode,
              Nat.mod_eq_of_lt ((S.ask t _ ln').isLt.trans_le hd),
              min_eq_right (Nat.le_of_lt_succ (S.ask t _ ln').isLt)]
          simp only [upd, ClassicalBitSchedule.update, Function.update_self, Function.comp_apply,
            ClassicalSchedule.toBitSchedule]
          congr 1
          have hfun : (lay.basis (loadedBits t hist)).1 lane = fun k : Fin d => loadedBits t hist
              (lay.order ⟨(finProdFinEquiv (lane, k)).val,
                lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt ((Nat.le_add_right _ _).trans lay.fits)⟩) :=
            funext fun k => layout_basis_addr lay _ lane k
          exact congrArg f ((congrArg (binaryCutDecode a d) hfun).trans hdec)
        · simp only [batchFlip, layout_basis_work]
          let w := lay.order ⟨lay.width * lay.addressBits + lay.width + s.val, by omega⟩
          have hw_not_addr : ¬ ∃ fl : Fin (width t.val * d), cAddr' (r := r) (d := d) fl.val
              (lt_of_lt_of_le fl.isLt (Nat.mul_le_mul_right d (le_maxWidthPrefix' width t.isLt))) = w := by
            rintro ⟨fl, hfl⟩
            obtain ⟨⟨ln, k⟩, rfl⟩ := finProdFinEquiv.surjective fl
            have he := lay.order.injective ((hord_addr ln k).trans hfl)
            have hv := congrArg Fin.val he; have := (finProdFinEquiv (ln, k)).isLt
            change (finProdFinEquiv (ln, k)).val = width t.val * d + width t.val + s.val at hv
            omega
          have hw_not_tgt : ∀ ln : Fin (width t.val), cHist' (r := r) (d := d) (widthOffset width t.val + ln.val)
              (by have := widthOffset_mono' width t.isLt; simp [widthOffset] at this; omega) ≠ w := by
            intro ln hln
            have he := lay.order.injective ((hord_tgt ln).trans hln)
            have hv := congrArg Fin.val he; have := ln.isLt
            change width t.val * d + ln.val = width t.val * d + width t.val + s.val at hv
            omega
          dsimp only [loadedBits]
          rw [dite_eq_right hw_not_addr, dite_eq_right hw_not_addr]
          unfold packState
          by_cases hw : w.val < widthOffset width r
          · rw [ite_eq_left hw, ite_eq_left hw]
            by_cases hex : ∃ (u : Fin r) (j : Fin (width u.val)), widthOffset width u.val + j.val = w.val
            · rw [dite_eq_left hex, dite_eq_left hex]
              have hne : hex.choose ≠ t := fun h => by
                have hno : ∀ {u : Fin r} (ju : Fin (width u.val)), u = t →
                    widthOffset width u.val + ju.val = w.val → False := by
                  rintro _ ju rfl hju; exact hw_not_tgt ju (Fin.ext (by simpa [cHist'] using hju))
                exact hno hex.choose_spec.choose h hex.choose_spec.choose_spec
              simp [upd, ClassicalBitSchedule.update, hne]
            · rw [dite_eq_right hex, dite_eq_right hex]
          · rw [ite_eq_right hw, ite_eq_right hw]
      simp only [EuclideanSpace.single, PiLp.single_apply]
      have hiff : lay.basis.symm (batchFlip (f ∘ binaryCutDecode a d) (lay.basis b)) = loadedBits t hist ↔
          b = loadedBits t upd := by
        constructor <;> intro h
        · rw [← hflip_loaded, ← h, Equiv.apply_symm_apply, batchFlip_involutive, Equiv.symm_apply_apply]
        · rw [h, ← hflip_loaded, Equiv.apply_symm_apply, batchFlip_involutive, Equiv.symm_apply_apply]
      by_cases hb : b = loadedBits t upd
      · rw [ite_eq_left hb, ite_eq_left (hiff.mpr hb)]
      · rw [ite_eq_right hb, ite_eq_right (fun h => hb (hiff.mp h))]
    -- Induct on prefix `k ≤ r` of stages.
    have hrun : ∀ (k : Nat) (hk : k ≤ r),
        runStages (p.stages.take k) f p.start =
          eval (if hlt : k < r then rGates ⟨k, hlt⟩ else fGates)
            (EuclideanSpace.single (packState (histAt k) false) 1) := by
      intro k hk; induction k with
      | zero =>
        simp only [List.take_zero, runStages, List.foldl_nil, histAt,
          ClassicalBitSchedule.history, packState_zero]
        rfl
      | succ k ih =>
        have hlt : k < r := hk
        have hlen : k < p.stages.length := by change k < p.rounds; omega
        rw [List.take_succ_eq_append_getElem hlen]
        simp only [runStages, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
        rw [ih hlt.le, dite_eq_left hlt, (hrGates_spec ⟨k, hlt⟩).2.2]
        have hzero : histAt k ⟨k, hlt⟩ = fun _ => false := by
          have hz : ∀ (s : Nat) (u : Fin r), s ≤ u.val → S.toBitSchedule.history f s u = fun _ => false := by
            intro s; induction s with
            | zero => intro _ _; rfl
            | succ s ihs =>
              intro u hu
              have hs : s < r' + 1 := lt_of_lt_of_le (by omega) u.isLt
              simp only [ClassicalBitSchedule.history, hs, dite_true, ClassicalBitSchedule.update]
              rw [Function.update_of_ne (fun h : u = ⟨s, hs⟩ => by have := congrArg Fin.val h; dsimp at this; omega)]
              exact ihs u (by omega)
          exact hz k ⟨k, hlt⟩ le_rfl
        have hor := hstage_oracle ⟨k, hlt⟩ (histAt k)
        rw [hor]
        have hgates_eq : (p.stages[k]'hlen).gates =
            (rGates ⟨k, hlt⟩).reverse ++ if h2 : k + 1 < r then rGates ⟨k + 1, h2⟩ else fGates := by
          simp only [p, compileClassicalSchedule, List.getElem_ofFn]; split <;> rfl
        rw [hgates_eq, eval_append, elementary_eval_reverse]
        have hnext : histAt (k + 1) = S.toBitSchedule.update f (histAt k) ⟨k, hlt⟩ := by
          have hlt' : k < r' + 1 := hlt
          dsimp only [histAt, ClassicalBitSchedule.history]
          rw [dite_eq_left hlt']
        rw [hnext]
    refine ⟨hrounds, hwidth, htq, by simp [GateQueryProgram.totalWires, classicalWires, hM], hgc_le,
      (hrGates_spec ⟨0, Nat.zero_lt_succ r'⟩).2.1, ?_, ?_⟩
    · intro s hs; simp only [compileClassicalSchedule, List.mem_ofFn] at hs
      rcases hs with ⟨t, rfl⟩
      intro g hg; simp only [List.mem_append, List.mem_reverse] at hg
      rcases hg with h1 | h2
      · exact (hrGates_spec t).2.1 g h1
      · split at h2
        · exact (hrGates_spec _).2.1 g h2
        · exact hfGates_spec.2.1 g h2
    · unfold GateQueryProgram.successProb GateQueryProgram.state
      have hfin := hrun r le_rfl
      rw [List.take_of_length_le (by simp [p, compileClassicalSchedule, r]),
        dite_eq_right (Nat.lt_irrefl r), hfGates_spec.2.2] at hfin
      rw [hfin]
      classical
      unfold eventProbability
      rw [Finset.sum_eq_single (packState (histAt r) (S.output (histAt r)))]
      · have hread : p.read (packState (histAt r) (S.output (histAt r))) = S.output (histAt r) := by
          simp only [p, compileClassicalSchedule, GateQueryProgram.read, Option.map_some, Option.getD_some]
          exact packState_out (r := r' + 1) (d := d) _ _
        have hev : S.toBitSchedule.eval f = S.output (histAt r) := rfl
        rw [ite_eq_left (by change p.read _ = S.output (histAt r); exact hread)]
        simp [EuclideanSpace.single]
      · intro b _ hne; simp [EuclideanSpace.single, hne]
      · intro ha; exact (ha (Finset.mem_univ _)).elim

private theorem countTrue_initial (k j : Nat) :
    countTrue (fun i : Fin k => decide (i.val + 1 ≤ j)) = min k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    cases j with
    | zero => simp [countTrue, List.ofFn_succ, List.ofFn_const, List.count_replicate]
    | succ j => simpa [countTrue, List.ofFn_succ, Nat.succ_min_succ] using ih j

private theorem intervalSchedule_eval {a r : Nat} {width : Nat → Nat}
    (hc : a + 1 ≤ ∏ t : Fin r, (width t.val + 1)) (i : Fin (a + 1)) :
    (intervalSchedule a width r).toBitSchedule.eval (thresholdAnswer i) = parityLabel i := by
  have hc0 : a + 1 ≤ residualCapacity width r 0 := by
    rwa [residualCapacity, ← Finset.range_eq_Ico, ← Fin.prod_univ_eq_prod_range (fun t => width t + 1)]
  have hagree : ∀ (t : Nat) (x y : ResponseHistory width r), (∀ u : Fin r, u.val < t → x u = y u) →
      searchLower width t x = searchLower width t y := fun t x y h =>
    Finset.sum_congr rfl fun u hu => by rw [h u (Finset.mem_filter.mp hu).2]
  have hstep : ∀ (t : Fin r) (x y : ResponseHistory width r), (∀ u : Fin r, u.val < t.val → x u = y u) →
      searchLower width (t.val + 1) y =
        searchLower width t.val x + residualCapacity width r (t.val + 1) * countTrue (y t) := by
    intro t x y h
    have hf : Finset.univ.filter (fun u : Fin r => u.val < t.val + 1) =
        insert t (Finset.univ.filter (fun u : Fin r => u.val < t.val)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
    rw [searchLower, hf, Finset.sum_insert (by simp), Nat.add_comm]
    exact congrArg (· + _) (hagree t.val x y h).symm
  have hunq : ∀ (s : Nat) (u : Fin r), s ≤ u.val →
      (intervalSchedule a width r).toBitSchedule.history (thresholdAnswer i) s u = fun _ => false := by
    intro s; induction s with
    | zero => intro _ _; rfl
    | succ s ih =>
      intro u hu
      have hs : s < r := lt_of_lt_of_le (by omega) u.isLt
      simp only [ClassicalBitSchedule.history, hs, dite_true, ClassicalBitSchedule.update,
        Function.update_of_ne (fun h : u = ⟨s, hs⟩ => by have := congrArg Fin.val h; dsimp at this; omega)]
      exact ih u (by omega)
  have hinv : ∀ (s : Nat), s ≤ r →
      let h := (intervalSchedule a width r).toBitSchedule.history (thresholdAnswer i) s
      searchLower width s h ≤ i.val ∧ i.val < searchLower width s h + residualCapacity width r s := by
    intro s hs; induction s with
    | zero => simp [searchLower, i.isLt.trans_le hc0]
    | succ s ih =>
      have hsr : s < r := hs
      let t : Fin r := ⟨s, hsr⟩
      let h := (intervalSchedule a width r).toBitSchedule.history (thresholdAnswer i) s
      let next := (intervalSchedule a width r).toBitSchedule.update (thresholdAnswer i) h t
      obtain ⟨hlo, hhi⟩ := ih hsr.le
      have hcap : 0 < residualCapacity width r (s + 1) :=
        Finset.prod_pos fun _ _ => Nat.succ_pos _
      have hhi' : i.val < searchLower width s h + (width s + 1) * residualCapacity width r (s + 1) := by
        simpa [residualCapacity, Finset.prod_eq_prod_Ico_succ_bot hsr] using hhi
      have hcnt : countTrue (next t) = (i.val - searchLower width s h) / residualCapacity width r (s + 1) := by
        let q := (i.val - searchLower width s h) / residualCapacity width r (s + 1)
        have hq : q ≤ width s := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hcap).mpr (by
          rw [Nat.succ_eq_add_one]; dsimp only [h] at hlo hhi' ⊢; omega))
        have hrec : next t = fun j : Fin (width s) => decide (j.val + 1 ≤ q) := by
          funext j
          have he : searchLower width t.val (fun u => if hu : u < t then h u else fun _ => false) =
              searchLower width s h :=
            hagree s (fun u => if hu : u < t then h u else fun _ => false) h
              (fun u hu => by simp [show u < t from hu])
          have hz : h t j = false := congrFun (hunq s t le_rfl) j
          simp only [next, ClassicalBitSchedule.update, Function.update_self, hz, Bool.false_xor,
            ClassicalSchedule.toBitSchedule, intervalSchedule, thresholdAnswer, min_le_iff,
            Nat.not_le_of_lt i.isLt, false_or]
          have hlo' : searchLower width s h ≤ i.val := hlo
          rw [show (decide ((searchLower width t.val fun u => if hu : u < t then h u else fun _ => false) +
              residualCapacity width r (t.val + 1) * (j.val + 1) ≤ i.val)) =
              decide (searchLower width s h + residualCapacity width r (s + 1) * (j.val + 1) ≤ i.val) by
            rw [he]]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, q]
          rw [Nat.le_div_iff_mul_le hcap, Nat.mul_comm (j.val + 1)]
          omega
        rw [hrec, countTrue_initial, min_eq_right hq]
      have hnext_eq : (intervalSchedule a width r).toBitSchedule.history (thresholdAnswer i) (s + 1) = next := by
        simp [ClassicalBitSchedule.history, hsr, next, t, h]
      rw [hnext_eq]
      have hs_eq := hstep t h next (fun u hu => by
        have hne : u ≠ t := ne_of_lt (show u < t from hu)
        simp [next, ClassicalBitSchedule.update, hne])
      have hs_eq' : searchLower width (s + 1) next =
          searchLower width s h + residualCapacity width r (s + 1) * countTrue (next t) := hs_eq
      change searchLower width (s + 1) next ≤ i.val ∧
        i.val < searchLower width (s + 1) next + residualCapacity width r (s + 1)
      rw [hs_eq', hcnt]
      have hlo' : searchLower width s h ≤ i.val := hlo
      have hmd := Nat.mod_add_div (i.val - searchLower width s h) (residualCapacity width r (s + 1))
      have hrm := Nat.mod_lt (i.val - searchLower width s h) hcap
      omega
  obtain ⟨hlo, hhi⟩ := hinv r le_rfl
  simp only [residualCapacity, Finset.Ico_self, Finset.prod_empty] at hhi
  have heq : searchLower width r ((intervalSchedule a width r).toBitSchedule.history (thresholdAnswer i) r) = i.val := by omega
  dsimp only [ClassicalBitSchedule.eval, parityLabel]
  change (searchLower width r ((intervalSchedule a width r).toBitSchedule.history (thresholdAnswer i) r) % 2 == 1) =
    (i.val % 2 == 1)
  rw [heq]

/-- UQ6 (compiled exact upper bound): whenever `a + 1 ≤ ∏ t : Fin r, (width t + 1)` and
`a + 2 ≤ 2 ^ d`, `intervalGateProgram a width r d` solves `OP_a` with probability `1` in
`elementaryLib` (using only `X, CNOT, CCNOT` gates) with explicit `rounds`, `totalQueries`,
`totalWires`, and `gateCount`. -/
theorem intervalGateProgram_exact {a r d : Nat} {width : Nat → Nat}
    (hc : a + 1 ≤ ∏ t : Fin r, (width t.val + 1)) (hd : a + 2 ≤ 2 ^ d) (i : Fin (a + 1)) :
    (intervalGateProgram a width r d).successProb (thresholdAnswer i) (parityLabel i) = 1 := by
  have h := (compileClassicalSchedule_spec (intervalSchedule a width r) d hd (thresholdAnswer i)).2.2.2.2.2.2.2
  rwa [intervalSchedule_eval hc i] at h

/-- UQ6 (compiled balanced-budget upper bound): whenever `a + 1 ≤ balancedCapacity r m`, there
exists a concrete reversible `elementaryLib` gate program solving `OP_a` exactly in `r` rounds
and at most `m` total queries with explicit wire and gate bounds. -/
theorem uq6_elementary_balanced_upper {a r m : Nat} (hb : a + 1 ≤ balancedCapacity r m) :
    let d := Nat.clog 2 (a + 2)
    ∃ (width : Nat → Nat),
      let p := intervalGateProgram a width r d
      p.rounds = r ∧
      p.totalQueries ≤ m ∧
      p.totalWires = 2 * p.totalQueries + maxWidthPrefix width r * d + 1 ∧
      p.gateCount ≤ (2 * p.totalQueries * d + 1) * (2 ^ p.totalQueries * (4 * p.totalQueries + 1)) ∧
      UsesOnlyClassical p.prepare ∧
      (∀ s ∈ p.stages, UsesOnlyClassical s.gates) ∧
      ∀ i : Fin (a + 1), p.successProb (thresholdAnswer i) (parityLabel i) = 1 := by
  obtain ⟨alloc, hlen, hsum, hp⟩ := (balanced_capacity_exact r m (a + 1)).mpr hb
  subst hlen
  let width (t : Nat) := alloc[t]?.getD 0
  let d := Nat.clog 2 (a + 2)
  have hd : a + 2 ≤ 2 ^ d := Nat.le_pow_clog (by decide) (a + 2)
  have hw : ∀ t : Fin alloc.length, width t.val = alloc[t.val] := fun t => by simp [width]
  have hM : (∑ t ∈ Finset.range alloc.length, width t) = alloc.sum := by
    rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
    exact congrArg List.sum (by simp only [hw, List.ofFn_getElem])
  have hc : a + 1 ≤ ∏ t : Fin alloc.length, (width t.val + 1) := by
    rw [← List.prod_ofFn]
    rwa [show (List.ofFn fun t : Fin alloc.length => width t.val + 1) = alloc.map (· + 1) by
      simpa only [hw] using List.ofFn_getElem_eq_map alloc (· + 1)]
  obtain ⟨hr, _, htq, htw, hgc, hcp, hcs, _⟩ :=
    compileClassicalSchedule_spec (intervalSchedule a width alloc.length) d hd (thresholdAnswer 0)
  refine ⟨width, hr, htq.symm ▸ hM.symm ▸ hsum, htq.symm ▸ htw, htq.symm ▸ hgc, hcp, hcs,
    intervalGateProgram_exact hc hd⟩

end ClassicalProofs

end NPOracle.QuantumQuery.GateCompile
