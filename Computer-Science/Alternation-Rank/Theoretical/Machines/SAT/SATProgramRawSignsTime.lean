import Theoretical.Machines.SAT.SATProgramRawSignsTM

namespace NPOracle.SATProgramRawSignsTM

open Turing StateTransition SATQueryCertificate Polynomial

noncomputable section

private def overhead (G : Generator) : Nat :=
  20 + (SATProgramAllFieldsTM.workSlots G).length *
    (StackRunSize.machineBound (SATProgramFieldMonotoneTM.machine G) + 1)

def signsExponent (G : Generator) : Polynomial Nat :=
  SATProgramFieldMonotoneTM.fieldExponent G + C 2 * X + C (overhead G + 18)

theorem timeBound_exponential (G : Generator) (L : Nat) :
    timeBound G L (SATProgramAllFieldsTM.selectedClock G L) ≤ 2 ^ (signsExponent G).eval L := by
  let exp := (SATProgramFieldMonotoneTM.fieldExponent G).eval L
  let e := 2 ^ exp
  let s := (SATProgramAllFieldsTM.workSlots G).length
  let m := StackRunSize.machineBound (SATProgramFieldMonotoneTM.machine G)
  let b := (2 : Nat)^L * e
  let box := (2 : Nat)^(2*L) * e
  have e_pos : 0 < e := Nat.two_pow_pos exp
  have positive : 0 < b := Nat.mul_pos (Nat.two_pow_pos L) e_pos
  have grow : L + 1 ≤ b :=
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := L))).trans (Nat.le_mul_of_pos_right _ e_pos)
  have e_le : e ≤ b := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos L)
  have work : L + e*m + 1 ≤ (m + 1)*b := by
    calc
      _ = L + 1 + e*m := by omega
      _ ≤ b + b*m := Nat.add_le_add grow (Nat.mul_le_mul_right _ e_le)
      _ = _ := by ring
  have per : SATProgramAllFieldsTM.roundClock G L e ≤ overhead G * b := by
    change 4*L + e + s*(L + e*m+1) + 15 ≤ (20 + s*(m+1))*b
    calc
      _ ≤ 4*b + b + s*((m+1)*b) + 15*b :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega : L ≤ b)) e_le)
          (Nat.mul_le_mul_left s work)) (Nat.le_mul_of_pos_right _ positive)
      _ = _ := by ring
  have combine : (2 : Nat)^L * b = box := by
    change (2 : Nat)^L * (2^L*e) = 2^(2*L)*e
    rw [← Nat.mul_assoc, ← pow_add, two_mul]
  have length : L + 1 ≤ (2 : Nat)^L := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have product : L * SATProgramAllFieldsTM.roundClock G L e ≤ overhead G * box := by
    calc
      _ ≤ 2^L * (overhead G * b) := Nat.mul_le_mul (by omega : L ≤ 2^L) per
      _ = overhead G * (2^L*b) := by ac_rfl
      _ = _ := by rw [combine]
  have header : headerClock L ≤ 16 * box := by
    unfold headerClock
    have nb := (Nat.pow_le_pow_left length 2).trans_eq (by rw [← pow_mul, Nat.mul_comm L 2])
    exact Nat.mul_le_mul_left _ (nb.trans (Nat.le_mul_of_pos_right _ e_pos))
  have box_pos : 0 < box := Nat.mul_pos (Nat.two_pow_pos _) e_pos
  have cost : timeBound G L (SATProgramAllFieldsTM.selectedClock G L) ≤ (overhead G + 18) * box := by
    change headerClock L + (L * SATProgramAllFieldsTM.roundClock G L e + 1) + 1 ≤ _
    calc
      _ ≤ 16*box + (overhead G * box + box) + box := by
        have one := Nat.succ_le_of_lt box_pos
        exact Nat.add_le_add (Nat.add_le_add header (Nat.add_le_add product one)) one
      _ = _ := by ring
  refine cost.trans ?_
  calc
    _ ≤ 2^(overhead G + 18) * box := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
    _ = 2 ^ (signsExponent G).eval L := by
      have decomposition : (signsExponent G).eval L = overhead G + 18 + 2*L + exp := by
        simp only [signsExponent, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, exp]
        omega
      rw [decomposition]
      unfold box e
      simp only [pow_add]
      ac_rfl

/-- A single finite machine checks the sign condition of all SAT-held
local fields from the raw input. The exponent includes header parsing,
both sign-plane scans, the interpreter, SAT search, and cleanup. -/
theorem run_raw_signs_exponential (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) :
    ∃ header c, RankHeaderTM.readHeader raw = some header ∧
      Nonempty (EvalsToInTime (machine G).step (initList (machine G) raw) (some c) (2 ^ (signsExponent G).eval raw.length)) ∧
      c.l = none ∧ (verdict c.var = some true ↔ Respects I.signs.graph (ProgramRank.system G I)) ∧
      (verdict c.var = some true → c.stk (input G) = header.circuits) := by
  obtain ⟨header, c, dec, ⟨run⟩, stop, correct, keep⟩ := run_raw_signs G parsed
  exact ⟨header, c, dec, ⟨⟨run.toEvalsTo, run.steps_le_m.trans (timeBound_exponential G raw.length)⟩⟩, stop, correct, keep⟩

end

end NPOracle.SATProgramRawSignsTM
