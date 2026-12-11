import Solution

/-! Small concrete witnesses for the definitions shared by the theorem statements. -/
open NPOracle

namespace Audit

/-- Two-query example with one negative edge `0 ->- 1`: `f_1 = 0`, `f_2(p) = 1 - p_1`. -/
private def neg2 : SignedDAG 2 where
  pos _ _ := False
  neg i j := i.val = 1 ∧ j.val = 0

private def sysH : System 2
  | ⟨0, _⟩, _ => True
  | ⟨1, _⟩, p => p ⟨0, Nat.zero_lt_one⟩ = false

private def w00 : Transcript 2 := fun _ => false
private def w01 : Transcript 2 := fun i => decide (i.val = 1)
private def w10 : Transcript 2 := fun i => decide (i.val = 0)
private def w11 : Transcript 2 := fun _ => true
private def lastBit : Transcript 2 → Bool := fun v => v ⟨1, by decide⟩

private def chain4 : Nat → Transcript 2
  | 0 => w00
  | 1 => w01
  | 2 => w10
  | _ => w11

private theorem sysH_respects : Respects neg2 sysH := by
  rintro ⟨i, hi⟩ p q hpq hp
  match i, hi with
  | 0, _ => trivial
  | 1, _ =>
    change q ⟨0, Nat.zero_lt_one⟩ = false
    have h := (hpq ⟨0, Nat.zero_lt_one⟩).2 ⟨rfl, rfl⟩
    cases hq : q ⟨0, Nat.zero_lt_one⟩ with
    | false => rfl
    | true =>
      change p ⟨0, Nat.zero_lt_one⟩ = false at hp
      rw [h hq] at hp; cases hp

private theorem chain4_compat : ∀ a b : Nat, a < b → b < 4 → Compatible neg2 (chain4 a) (chain4 b)
  | 0, _, _, _ => fun _ hi => by cases hi
  | 1, 2, _, _ => fun ⟨i, hi⟩ hi1 hle =>
    match i, hi with
    | 0, _ => by cases hi1
    | 1, _ => False.elim (by have h := (hle ⟨0, Nat.zero_lt_one⟩).2 ⟨rfl, rfl⟩ rfl; cases h)
  | _, 3, _, _ => fun _ _ _ => rfl
  | _ + 1, 0, hab, _ | _ + 1, 1, hab, _ | _ + 2, 2, hab, _ => by omega
  | _, _ + 4, _, hb => by omega

/-- The chain `00 -> 01 -> 10` is certified in `H` and changes the last bit twice,
while `00 -> 01 -> 10 -> 11` reaches rank 3 in the top system. -/
example : RankAtLeast neg2 lastBit sysH 2 ∧ RankAtLeast neg2 lastBit (topSystem 2) 3 := by
  constructor
  · refine (NPOracle.rankThreshold neg2 lastBit sysH sysH_respects 2).2 ?_
    refine ⟨fun a => chain4 a.val, rfl, ?_, fun a b hab => chain4_compat a.val b.val hab (by omega), ?_⟩
    · rintro ⟨j, hj⟩; match j with | 0 | 1 => intro h; cases h
    · rintro ⟨a, ha⟩ ⟨i, hi⟩ _ h
      match a, i with
      | 0, _ => cases h
      | 1, 0 => cases h
      | 1, 1 => rfl
      | 2, 0 => trivial
      | 2, 1 => cases h
  · refine (NPOracle.rankThreshold neg2 lastBit (topSystem 2) (fun _ _ _ _ _ => trivial) 3).2 ?_
    refine ⟨fun a => chain4 a.val, rfl, ?_, fun a b hab => chain4_compat a.val b.val hab b.isLt,
      fun _ _ _ _ => trivial⟩
    rintro ⟨j, hj⟩; match j with | 0 | 1 | 2 => intro h; cases h

/-- In `H`, `11` is not certifiable. -/
example : ¬ Certified sysH w11 := by
  intro hc
  have h := hc ⟨1, by decide⟩ (by decide) rfl
  cases h

/-- `acceptingAssignments` separates a satisfiable predicate from constant false. -/
example : acceptingAssignments (fun x : Transcript 1 => x 0) = 1 ∧
    acceptingAssignments (fun _ : Transcript 1 => false) = 0 := by
  decide

end Audit
