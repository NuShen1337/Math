import Theoretical.Hierarchy.Toda.TodaPolynomialModel
import Theoretical.Hierarchy.Toda.TodaTwoBlocks
import Theoretical.Machines.Core.TM2ClockCircuit

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue RawParityWitnessVerifierTM LocalArithmetization
  BoundedTM2 BatchAdvice

namespace Poly

variable {f g : Nat → Nat}

theorem const (c : Nat) : Poly (fun _ => c) :=
  ⟨Polynomial.C c, fun n => by simp⟩

theorem arg : Poly (fun n => n) :=
  ⟨Polynomial.X, fun n => by simp⟩

theorem bound (hg : Poly g) (h : ∀ n, f n ≤ g n) : Poly f := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, fun n => (h n).trans (hp n)⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun n => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp n) (hq n)⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun n => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp n) (hq n)⟩

theorem pow (hf : Poly f) (k : Nat) : Poly (fun n => f n ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun n => by rw [Polynomial.eval_pow]; exact Nat.pow_le_pow_left (hp n) k⟩

theorem eval (hf : Poly f) (q : Polynomial Nat) : Poly (fun n => q.eval (f n)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨q.comp p, fun n => by
    rw [Polynomial.eval_comp]
    exact nat_polynomial_eval_monotone q (hp n)⟩

/-- The individual lengths can vary nonmonotonically. Only the
bounding polynomial needs to be monotone. -/
theorem sum_prefix (hf : Poly f) (hg : Poly g) :
    Poly (fun n => ∑ i : Fin (g n + 1), f i.val) := by
  obtain ⟨p, hp⟩ := hf
  refine ((hg.add (const 1)).mul (hg.eval p)).bound fun n => ?_
  calc
    _ ≤ ∑ _i : Fin (g n + 1), p.eval (g n) := Finset.sum_le_sum fun i _ =>
      (hp i.val).trans (nat_polynomial_eval_monotone p (Nat.le_of_lt_succ i.isLt))
    _ = _ := by simp

theorem raw_bound {h s : Nat → Nat} (hf : Poly f) (hg : Poly g) (hh : Poly h) (hs : Poly s) :
    Poly fun n => rawQueryWordBound (f n) (g n) (h n) (s n) := by
  have a := hf.add ((hg.add (const 1)).mul hh)
  have b := (const 5).add ((const 2).mul hh)
  have c := (const 1).add ((hs.pow 4).mul ((const 11).add ((const 4).mul hh)))
  have d := (b.add (hg.mul c)).add (hs.mul ((const 1).add ((const 2).mul hh)))
  exact (a.add (const 1)).add ((a.add (const 3)).add (((const 5).add a).mul d))

theorem target (hf : Poly f) (hg : Poly g) :
    Poly fun n => BinarySumCheckField.target (f n) (g n) :=
  ((((const 4).mul hf).mul hg).add hg).add (const 1)

theorem field_cap : Poly wordParityFieldCap :=
  (const 2).mul (target ((const 4).mul arg) (((const 9).mul arg).add (const 1)))

theorem query_count : Poly wordParityQueryCountBound :=
  (const 1).add (((const 4).mul arg).mul ((((const 9).mul arg).add (const 2)).mul field_cap))

theorem query_length : Poly wordParityQueryLengthBound :=
  arg.add (raw_bound ((const 4).mul arg) (((const 3).mul arg).add (const 1)) field_cap field_cap)

theorem coins : Poly wordParityCoinCountBound :=
  ((const 4).mul arg).mul (field_cap.bound (fun _ =>
    Nat.lt_two_pow_self.le.trans (width_pow_bound _ _)))

theorem clock : Poly timeBound :=
  (((const 32).mul ((((const 2).mul arg).add (const 1)).pow 2)).add
    ((const 5).mul arg)).add (const 8)

theorem space : Poly capacity :=
  (arg.add (clock.mul (const _))).add (const 1)

theorem nodes : Poly parityCircuitNodeBound := by
  unfold parityCircuitNodeBound
  simp only [enumerate_bits_length]
  exact ((clock.add (const 1)).mul ((const _).add (space.mul (const _)))).mul (const _)

attribute [local irreducible] parityGateCircuit parityCircuitNodeBound

theorem gates : Poly (fun n => (parityGateCircuit n).gateCount) :=
  ((const 3).mul nodes).bound parity_gate_circuit_size

theorem constraints : Poly (fun n => (parityConstraints n).length) := by
  simp only [parityConstraints, GateCircuit.constraints, List.length_append, List.length_ofFn,
    List.length_cons, List.length_nil]
  exact gates.add (const 1)

theorem degree : Poly (fun n => degreeBound (parityConstraints n)) :=
  (((const 3).mul gates).add (const 1)).bound fun n =>
    GateCircuit.gate_constraint_degree_bound (parityGateCircuit n)

theorem field_card : Poly (fun n => 2 ^ selectedParityFieldWidth n) :=
  ((const 2).mul (target arg degree)).bound selected_parity_card_bound

theorem field_width : Poly selectedParityFieldWidth :=
  field_card.bound fun _ => Nat.lt_two_pow_self.le

theorem coordinate_length : Poly limit :=
  raw_bound (arg.add gates) constraints field_width field_card

attribute [local irreducible] selectedParityFieldWidth parityConstraints limit

theorem repeats : Poly (fun n => parityRepeats n (selectedParityFieldWidth n)) :=
  (const 2).mul ((const 8).mul (((const 100).mul (degree.add (const 1))).mul field_width))

variable (A : PolynomialSATBatchDecision)

theorem calls : Poly (fun n => slots A (limit n)) :=
  (coordinate_length.eval A.time).add (const 1)

theorem query_width : Poly (fun n => width A (limit n)) :=
  ((((const 2).mul coordinate_length).add (const 1)).add (coordinate_length.eval A.coins)).add
    ((coordinate_length.eval A.time).mul (const _))

theorem position_count : Poly (positions A) :=
  (degree.add (const 1)).mul (field_width.mul (repeats.mul (calls A)))

theorem tape_count : Poly (fun n => adviceTapeCount n (positions A n)) :=
  ((const 4800).mul (arg.add (const 1))).mul ((position_count A).pow 2)

theorem row : Poly (rowBits A) :=
  ((tape_count A).mul ((arg.mul field_width).add
    (repeats.mul (coordinate_length.eval A.coins)))).add ((tape_count A).mul (position_count A))

theorem evidence : Poly (evidenceBits A) :=
  ((tape_count A).mul (position_count A)).mul ((const 1).add (query_width A))

theorem advice : Poly (adviceBits A) := (row A).sum_prefix query_length

theorem certificates : Poly (proofBits A) := (evidence A).sum_prefix query_length

theorem checker_rounds : Poly (rounds A) :=
  ((advice A).add query_length).add (const 2)

theorem fixed : Poly (fixedBits A) := (checker_rounds A).mul coins

theorem first : Poly (claimBits A) :=
  ((advice A).add (certificates A)).add
    ((checker_rounds A).mul (query_count.mul ((const 2).add (certificates A))))

theorem second : Poly (challengeBits A) :=
  (query_length.add (const 1)).add ((const 2).mul (certificates A))

end Poly

end NPOracle.TodaExistential.Timed.PaddedBatch
