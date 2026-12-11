import Theoretical.Rank.ActualRankWorkModel
import Theoretical.Machines.Circuits.CircuitWork
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.ActualRankEncoding

private theorem allWithWork_result {α : Type} (test : α → Bool × Nat) (xs : List α) :
    (allWithWork test xs).1 = xs.all (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [allWithWork, List.all_cons, ih]

private theorem allWithWork_bound {α : Type} (test : α → Bool × Nat) (xs : List α) (b : Nat)
    (h : ∀ a, (test a).2 ≤ b) : (allWithWork test xs).2 ≤ xs.length * b := by
  induction xs with
  | nil => simp [allWithWork]
  | cons a rest ih =>
    simp only [allWithWork, List.length_cons, Nat.succ_mul]
    have ha := h a
    omega

private theorem finWithWork_bound {m r : Nat} (test : Fin m → Bool × Nat) (b : Nat) (hm : m ≤ r)
    (h : ∀ a, (test a).2 ≤ b) : (allWithWork test (List.finRange m)).2 ≤ r * b := by
  have h' := allWithWork_bound test (List.finRange m) b h
  rw [List.length_finRange] at h'
  exact h'.trans (Nat.mul_le_mul_right _ hm)

@[simp] theorem respectsWithWork_result (I : Instance) : (respectsWithWork I).1 = respectsBit I := by
  simp only [respectsWithWork, respectsBit, allWithWork_result, BooleanCircuit.evalWithWork_correct]

@[simp] theorem certifiedWithWork_result (I : Instance) (v : Transcript I.queries) :
    (certifiedWithWork I v).1 = certifiedBit I v := by
  simp only [certifiedWithWork, certifiedBit, allWithWork_result, BooleanCircuit.evalWithWork_correct]

@[simp] theorem pairWithWork_result {n : Nat} (G : CertificateVerifier.Signs n) (a b : Transcript n) :
    (pairWithWork G a b).1 = CertificateVerifier.pairTest G a b := by
  simp only [pairWithWork, CertificateVerifier.pairTest, allWithWork_result]

private theorem guarded_pair_result (I : Instance) (v : Fin (I.threshold + 1) → Transcript I.queries)
    (i j : Fin (I.threshold + 1)) :
    (if i < j then pairWithWork I.signs (v i) (v j) else (true, 0)).1 =
      CertificateVerifier.implies (decide (i < j)) (CertificateVerifier.pairTest I.signs (v i) (v j)) := by
  by_cases h : i < j <;> simp [h, CertificateVerifier.implies]

private theorem row_result (I : Instance) (v : Fin (I.threshold + 1) → Transcript I.queries)
    (i : Fin (I.threshold + 1)) : (rowWithWork I v i).1 =
    (certifiedBit I (v i) && (List.finRange (I.threshold + 1)).all (fun j =>
      CertificateVerifier.implies (decide (i < j)) (CertificateVerifier.pairTest I.signs (v i) (v j)))) := by
  simp only [rowWithWork, allWithWork_result, certifiedWithWork_result, guarded_pair_result]

private theorem alternate_result (I : Instance) (v : Fin (I.threshold + 1) → Transcript I.queries) :
    (alternatingWithWork I v).1 = (List.finRange I.threshold).all (fun i =>
      Bool.xor (I.outputCircuit.eval (v i.castSucc)) (I.outputCircuit.eval (v i.succ))) := by
  simp only [alternatingWithWork, allWithWork_result, BooleanCircuit.evalWithWork_correct]

@[simp] theorem witnessWithWork_result (I : Instance) (bits : List Bool) :
    (witnessWithWork I bits).1 = ThresholdEncoding.checkWitness I.threshold I.signs I.outputCircuit.eval (certifiedBit I) bits := by
  by_cases h : I.threshold < 2 ^ I.queries ∧ bits.length = (I.threshold + 1) * I.queries
  · simp only [witnessWithWork, ThresholdEncoding.checkWitness, ite_eq_left h, alternate_result,
      allWithWork_result, row_result, CertificateVerifier.check]
  · simp only [witnessWithWork, ThresholdEncoding.checkWitness, ite_eq_right h]

theorem checkInstanceWithWork_result (I : Instance) (bits : List Bool) :
    (checkInstanceWithWork I bits).1 = checkInstance I bits := by
  cases h : respectsBit I <;> simp [checkInstanceWithWork, checkInstance, h]

theorem checkEncodingWithWork_result (input witness : List Bool) :
    (checkEncodingWithWork input witness).1 = checkEncoding input witness := by
  cases hi : readInstance input <;> simp [checkEncodingWithWork, checkEncoding, hi, checkInstanceWithWork_result]

private theorem respectsWithWork_bound (I : Instance) (nodes : Nat)
    (hlocal : ∀ i, (I.localCircuit i).formulaNodes ≤ nodes) :
    (respectsWithWork I).2 ≤ respectsBudget I.queries nodes := by
  unfold respectsWithWork respectsBudget
  apply finWithWork_bound _ _ (Nat.le_refl _)
  intro i
  have hp : 2 ^ i.val ≤ 2 ^ I.queries := Nat.pow_le_pow_right (by decide) i.isLt.le
  apply finWithWork_bound _ _ hp
  intro a
  apply finWithWork_bound _ _ hp
  intro b
  have left := ((I.localCircuit i).evalWithWork_bound (binaryTranscript i.val a.val)).trans
    (Nat.mul_le_mul_left 3 (hlocal i))
  have right := ((I.localCircuit i).evalWithWork_bound (binaryTranscript i.val b.val)).trans
    (Nat.mul_le_mul_left 3 (hlocal i))
  have hi := i.isLt
  dsimp only
  omega

private theorem certifiedWithWork_bound (I : Instance) (nodes : Nat)
    (hlocal : ∀ i, (I.localCircuit i).formulaNodes ≤ nodes) (v : Transcript I.queries) :
    (certifiedWithWork I v).2 ≤ I.queries * (3 * nodes) := by
  unfold certifiedWithWork
  apply finWithWork_bound _ _ (Nat.le_refl _)
  intro i
  exact ((I.localCircuit i).evalWithWork_bound (history v i)).trans (Nat.mul_le_mul_left 3 (hlocal i))

private theorem pairWithWork_bound {n : Nat} (G : CertificateVerifier.Signs n) (a b : Transcript n) :
    (pairWithWork G a b).2 ≤ n * (n + 1) := by
  unfold pairWithWork
  apply finWithWork_bound _ _ (Nat.le_refl _)
  intro i
  exact Nat.add_le_add_right i.isLt.le 1

private theorem alternatingWithWork_bound (I : Instance) (nodes : Nat)
    (hout : I.outputCircuit.formulaNodes ≤ nodes) (v : Fin (I.threshold + 1) → Transcript I.queries) :
    (alternatingWithWork I v).2 ≤ I.threshold * (6 * nodes) := by
  unfold alternatingWithWork
  apply finWithWork_bound _ _ (Nat.le_refl _)
  intro i
  have left := (I.outputCircuit.evalWithWork_bound (v i.castSucc)).trans (Nat.mul_le_mul_left 3 hout)
  have right := (I.outputCircuit.evalWithWork_bound (v i.succ)).trans (Nat.mul_le_mul_left 3 hout)
  dsimp only
  omega

private theorem rowWithWork_bound (I : Instance) (nodes : Nat) (hlocal : ∀ i, (I.localCircuit i).formulaNodes ≤ nodes)
    (v : Fin (I.threshold + 1) → Transcript I.queries) (i : Fin (I.threshold + 1)) :
    (rowWithWork I v i).2 ≤ I.queries * (3 * nodes) + (I.threshold + 1) * (I.queries * (I.queries + 1)) := by
  unfold rowWithWork
  apply Nat.add_le_add (certifiedWithWork_bound I nodes hlocal (v i))
  apply finWithWork_bound _ _ (Nat.le_refl _)
  intro j
  by_cases h : i < j
  · simpa only [ite_eq_left h] using pairWithWork_bound I.signs (v i) (v j)
  · simp [h]

private theorem witnessWithWork_bound (I : Instance) (nodes : Nat)
    (hout : I.outputCircuit.formulaNodes ≤ nodes) (hlocal : ∀ i, (I.localCircuit i).formulaNodes ≤ nodes)
    (bits : List Bool) : (witnessWithWork I bits).2 ≤ witnessBudget I.queries nodes (2 ^ I.queries) := by
  unfold witnessWithWork witnessBudget
  split
  · rename_i hk
    apply Nat.add_le_add
    · exact Nat.add_le_add_left ((alternatingWithWork_bound I nodes hout _).trans
        (Nat.mul_le_mul_right _ hk.1.le)) _
    · let v : Fin (I.threshold + 1) → Transcript I.queries := ThresholdEncoding.readTable bits
      have hrows : I.threshold + 1 ≤ 2 ^ I.queries := hk.1
      refine finWithWork_bound (rowWithWork I v) _ hrows ?_
      intro i
      exact (rowWithWork_bound I nodes hlocal v i).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right (I.queries * (I.queries + 1)) hrows) _)
  · exact Nat.zero_le _

private theorem checkInstanceWithWork_bound (I : Instance) (nodes : Nat)
    (hout : I.outputCircuit.formulaNodes ≤ nodes) (hlocal : ∀ i, (I.localCircuit i).formulaNodes ≤ nodes)
    (bits : List Bool) : (checkInstanceWithWork I bits).2 ≤
      respectsBudget I.queries nodes + witnessBudget I.queries nodes (2 ^ I.queries) := by
  have hr := respectsWithWork_bound I nodes hlocal
  have hw := witnessWithWork_bound I nodes hout hlocal bits
  unfold checkInstanceWithWork
  dsimp only
  split
  · exact Nat.add_le_add hr hw
  · exact hr.trans (Nat.le_add_right _ _)

private theorem budgets_mono {n L : Nat} (hn : n ≤ L) :
    respectsBudget n L + witnessBudget n L (2 ^ n) ≤ verifierBudget L := by
  have hpow : 2 ^ n ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hn
  unfold verifierBudget respectsBudget witnessBudget
  apply Nat.add_le_add
  · exact Nat.mul_le_mul hn (Nat.mul_le_mul hpow (Nat.mul_le_mul hpow (by omega)))
  · refine Nat.add_le_add (Nat.add_le_add hn (Nat.mul_le_mul_right _ hpow)) (Nat.mul_le_mul hpow ?_)
    apply Nat.add_le_add (Nat.mul_le_mul_right _ hn)
    exact Nat.mul_le_mul hpow (Nat.mul_le_mul hn (Nat.succ_le_succ hn))

private theorem local_nodes_le_sum (I : Instance) (i : Fin I.queries) :
    (I.localCircuit i).formulaNodes ≤ ((List.finRange I.queries).map fun j => (I.localCircuit j).formulaNodes).sum := by
  have hm := List.mem_finRange i
  generalize List.finRange I.queries = js at hm ⊢
  induction js with
  | nil => exact (List.not_mem_nil hm).elim
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_add_right _ _
    · exact (ih hm).trans (Nat.le_add_left _ _)

/-- The work counter is bounded on all input and certificate strings,
including parse failures and certificates with an invalid length. -/
theorem checkEncodingWithWork_bound (input witness : List Bool) :
    (checkEncodingWithWork input witness).2 ≤ verifierBudget input.length := by
  cases hi : readInstance input with
  | none => simp [checkEncodingWithWork, hi]
  | some I =>
    have hsize := readInstance_nodes hi
    have hq : I.queries ≤ input.length := by omega
    have hout : I.outputCircuit.formulaNodes ≤ input.length := by omega
    have hlocal (i : Fin I.queries) : (I.localCircuit i).formulaNodes ≤ input.length := by
      have hi := local_nodes_le_sum I i
      omega
    rw [checkEncodingWithWork, hi]
    exact (checkInstanceWithWork_bound I input.length hout hlocal witness).trans (budgets_mono hq)

theorem verifierBudget_exponential (L : Nat) : verifierBudget L ≤ 20 * (L + 1) ^ 2 * 2 ^ (L + L) := by
  let p := 2 ^ L
  have hp : 0 < p := Nat.two_pow_pos L
  have hpProd : p ≤ p * p := Nat.le_mul_of_pos_right _ hp
  have hone : 1 ≤ p * p := hp.trans_le hpProd
  have hpoly : 11 * L ^ 2 + 9 * L ≤ 20 * (L + 1) ^ 2 := by
    rw [show (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 by ring, Nat.mul_add, Nat.mul_add]
    omega
  calc
    verifierBudget L = (8 * L ^ 2 + 2 * L) * (p * p) + (3 * L ^ 2 + 6 * L) * p + L := by
      unfold verifierBudget respectsBudget witnessBudget p
      ring
    _ ≤ (8 * L ^ 2 + 2 * L) * (p * p) + (3 * L ^ 2 + 6 * L) * (p * p) + L * (p * p) := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpProd) _)
        (Nat.le_mul_of_pos_right L (show 0 < p * p from hone))
    _ = (11 * L ^ 2 + 9 * L) * (p * p) := by ring
    _ ≤ 20 * (L + 1) ^ 2 * (p * p) := Nat.mul_le_mul_right _ hpoly
    _ = 20 * (L + 1) ^ 2 * 2 ^ (L + L) := by rw [Nat.pow_add]

end NPOracle.ActualRankEncoding
