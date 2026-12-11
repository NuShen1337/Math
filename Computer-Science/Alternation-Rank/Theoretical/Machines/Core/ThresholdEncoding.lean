import Theoretical.Machines.Core.ThresholdEncodingModel
import Paper.CompleteNegative
import Mathlib.Data.List.OfFn

namespace NPOracle.ThresholdEncoding

@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

@[simp] theorem readUnary_encode (n : Nat) (suffix : List Bool) :
    readUnary (unary n ++ suffix) = some (n, suffix) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readUnary (unary n ++ suffix)).map _ = _
    rw [ih]
    rfl

theorem readUnary_length {bits suffix : List Bool} {n : Nat} (h : readUnary bits = some (n, suffix)) :
    bits.length = n + 1 + suffix.length := by
  induction bits generalizing n suffix with
  | nil => cases h
  | cons b bits ih =>
    cases b
    · change some (0, bits) = some (n, suffix) at h
      cases h
      simp [Nat.add_comm]
    · cases htail : readUnary bits with
      | none => simp [readUnary, htail] at h
      | some v =>
        obtain ⟨m, rest⟩ := v
        have hlen := ih htail
        simp only [readUnary, htail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons, hlen]
        omega

@[simp] theorem encodeNat_length (n : Nat) : (encodeNat n).length = n.size := List.length_ofFn

private theorem binaryValue_cast {m n : Nat} (h : m = n) (v : Transcript n) :
    binaryValue (fun i => v (Fin.cast h i)) = binaryValue v := by subst h; rfl

theorem readNat_ofFn {n : Nat} (v : Transcript n) : readNat (List.ofFn v) = binaryValue v := by
  unfold readNat
  rw [show (List.ofFn v).get = fun i => v (Fin.cast List.length_ofFn i) from funext (List.get_ofFn v)]
  exact binaryValue_cast _ v

@[simp] theorem readNat_encode (n : Nat) : readNat (encodeNat n) = n := by
  rw [encodeNat, readNat_ofFn, binaryValue_encode, Nat.mod_eq_of_lt (Nat.lt_size_self n)]

private theorem forest_lengths {n : Nat} {α : Type} (xs : List α) (children : α → UnboundedFormula (Fin n))
    (h : ∀ i ∈ xs, (children i).size < (encodeFormula (children i)).length ∧
      (encodeFormula (children i)).length + 1 ≤ (5 + n) * (children i).size) :
    let size := (xs.map fun i => (children i).size).sum
    let len := (xs.flatMap fun i => encodeFormula (children i)).length
    size ≤ len ∧ len + xs.length ≤ (5 + n) * size := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := h i List.mem_cons_self
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add]
    omega

theorem formula_lengths {n : Nat} (p : UnboundedFormula (Fin n)) :
    p.size < (encodeFormula p).length ∧ (encodeFormula p).length + 1 ≤ (5 + n) * p.size := by
  induction p with
  | literal b => simp [UnboundedFormula.size, encodeFormula]; omega
  | input i =>
    have hi := i.isLt
    simp only [UnboundedFormula.size, encodeFormula, List.length_append, List.length_cons, List.length_nil,
      unary_length, Nat.mul_one]
    omega
  | neg p ih =>
    simp only [UnboundedFormula.size, encodeFormula, List.length_append, List.length_cons, List.length_nil, Nat.mul_add]
    omega
  | @all k f ih | @any k f ih =>
    obtain ⟨hl, hu⟩ := forest_lengths (List.finRange k) f (fun i _ => ih i)
    rw [List.length_finRange] at hu
    simp only [UnboundedFormula.size, encodeFormula, List.length_append, List.length_cons, List.length_nil,
      unary_length, Nat.mul_add]
    omega

private theorem child_size_le_sum {n k : Nat} (f : Fin k → UnboundedFormula (Fin n)) (i : Fin k) :
    (f i).size ≤ ((List.finRange k).map fun j => (f j).size).sum := by
  have hi : i ∈ List.finRange k := List.mem_finRange i
  generalize List.finRange k = xs at hi ⊢
  induction xs with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem arguments_encode {n k fuel : Nat} (f : Fin k → UnboundedFormula (Fin n))
    (h : ∀ i suffix, readFormula n fuel (encodeFormula (f i) ++ suffix) = some (f i, suffix))
    (suffix : List Bool) :
    readArguments n fuel k ((List.finRange k).flatMap (fun i => encodeFormula (f i)) ++ suffix) = some (f, suffix) := by
  induction k generalizing suffix with
  | zero =>
    have hf : f = Fin.elim0 := funext fun i => i.elim0
    simp [readArguments, hf]
  | succ k ih =>
    have hs := ih (fun j => f j.succ) (fun j rest => h j.succ rest) suffix
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc, readArguments, h]
    simp only [bind, Option.bind_some, hs]
    rw [show Fin.cons (f 0) (fun j => f j.succ) = f from Fin.cons_self_tail f]
    rfl

@[simp] theorem readFormula_encode {n : Nat} (p : UnboundedFormula (Fin n)) (fuel : Nat) (h : p.size < fuel)
    (suffix : List Bool) : readFormula n fuel (encodeFormula p ++ suffix) = some (p, suffix) := by
  induction p generalizing fuel suffix with
  | literal b =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [encodeFormula, readFormula]
  | input i =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp [encodeFormula, readFormula, i.isLt]
  | neg p ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hp : p.size < fuel := by simp only [UnboundedFormula.size] at h; omega
      simp [encodeFormula, readFormula, ih fuel hp suffix]
  | @all k f ih | @any k f ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hf (i : Fin k) (rest : List Bool) :
          readFormula n fuel (encodeFormula (f i) ++ rest) = some (f i, rest) := by
        have hl := child_size_le_sum f i
        simp only [UnboundedFormula.size] at h
        exact ih i fuel (by omega) rest
      simp [encodeFormula, List.append_assoc, readFormula, arguments_encode f hf suffix]

@[simp] theorem encodeSign_length {n : Nat} (sign : (i : Fin n) → Fin i.val → Bool) :
    (encodeSign sign).length = n * n := List.length_ofFn

@[simp] theorem encodeSigns_length {n : Nat} (G : CertificateVerifier.Signs n) :
    (encodeSigns G).length = 2 * (n * n) := by simp [encodeSigns, Nat.two_mul]

@[simp] theorem encodeTable_length {rows columns : Nat} (bit : Fin rows → Fin columns → Bool) :
    (encodeTable bit).length = rows * columns := List.length_ofFn

@[simp] theorem readTable_encode {r c : Nat} (bit : Fin r → Fin c → Bool) (i : Fin r) (j : Fin c)
    (suffix : List Bool) : readTable (encodeTable bit ++ suffix) i j = bit i j := by
  unfold readTable
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · simp only [encodeTable, List.getElem?_ofFn, dite_eq_left (Fin.isLt _), Option.getD_some]
    rw [show (⟨(finProdFinEquiv (i, j)).val, _⟩ : Fin (r * c)) = finProdFinEquiv (i, j) from rfl,
      Equiv.symm_apply_apply]
  · simp only [encodeTable_length]
    exact Fin.isLt _

private theorem readSign_encode {n : Nat} (sign : (i : Fin n) → Fin i.val → Bool)
    (i : Fin n) (j : Fin i.val) (suffix : List Bool) :
    readSign n (encodeSign sign ++ suffix) i j = sign i j := by
  unfold readSign encodeSign
  rw [readTable_encode]
  exact dite_eq_left j.isLt

@[simp] theorem readSigns_encode {n : Nat} (G : CertificateVerifier.Signs n) (suffix : List Bool) :
    readSigns n (encodeSigns G ++ suffix) = G := by
  cases G with
  | mk pos neg =>
    unfold readSigns encodeSigns
    rw [List.append_assoc, List.drop_left' (encodeSign_length pos)]
    congr 1 <;> funext i j <;> exact readSign_encode _ _ _ _

theorem readInstance_encode (I : Instance) : readInstance (encodeInstance I) = some I := by
  cases I with
  | mk lastBit n signs formula k =>
    have hcut : 2 * (n * n) ≤ (encodeSigns signs ++ (encodeFormula formula ++ encodeNat k)).length := by simp
    have hfuel : formula.size < (encodeFormula formula ++ encodeNat k).length :=
      (formula_lengths formula).1.trans_le (by simp)
    simp only [encodeInstance, readInstance, List.append_assoc, readUnary_encode, bind, Option.bind_some]
    rw [ite_eq_left hcut, readSigns_encode, List.drop_left' (encodeSigns_length signs),
      readFormula_encode formula _ hfuel, Option.bind_some, Option.pure_def, readNat_encode]

theorem encoded_iff (I : Instance) : Language (encodeInstance I) ↔ Accepts I := by
  constructor
  · rintro ⟨J, hJ, h⟩
    rw [readInstance_encode, Option.some.injEq] at hJ
    exact hJ.symm ▸ h
  · exact fun h => ⟨I, readInstance_encode I, h⟩

theorem instance_length (I : Instance) : (encodeInstance I).length ≤
    I.queries + 2 + 2 * (I.queries * I.queries) + (5 + I.queries) * I.formula.size + I.threshold.size := by
  have h := (formula_lengths I.formula).2
  simp only [encodeInstance, List.length_cons, List.length_append, unary_length, encodeSigns_length, encodeNat_length]
  omega

end NPOracle.ThresholdEncoding
