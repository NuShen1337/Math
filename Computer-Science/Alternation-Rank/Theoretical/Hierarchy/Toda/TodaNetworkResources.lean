import Theoretical.Hierarchy.Toda.TodaPrefixQuery
import Theoretical.Hierarchy.Toda.TodaPrefixResources
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.TodaExistential.Network

open ParityIsolation UnboundedFormula BinaryResidue ActualRankEncoding ThresholdEncoding

section Costs

variable {R : Type} [Semiring R]

def widthCost (q w : R) := q + q * (w + 1)
def staticCost (q w a b : R) := 1 + (b + (1 + q * (10 + a + 2 * w)))

def voteCost (r : R) := 1 + (1 + (r + 1) * 9 + (1 + 2 * r * (1 + (r + 1) * 23))) + 1

def hashCost (n : R) :=
  1 + (1 + (n + 2) * 9 + (1 + n * (1 + (n + 2) * 25))) + (1 + (n + 2) * 2)

def negCost (w a : R) := staticCost 1 w a 3

def exCost (n w a : R) :=
  let r := 8 * (n + 4)
  let q := 9 * (n + 3)
  let amp := staticCost (2 * r) w a (voteCost r)
  let u := n + widthCost (2 * r) w
  let iso := staticCost q u (1 + (hashCost n + amp)) (1 + (1 + q * 1))
  staticCost 2 (widthCost q u) iso 4

def exWidth (n w : R) :=
  widthCost 2 (widthCost (9 * (n + 3)) (n + widthCost (2 * (8 * (n + 4))) w))

def allCost (n w a : R) :=
  negCost (exWidth n (widthCost 1 w)) (exCost n (widthCost 1 w) (negCost w a))

def exExtra (n a : R) :=
  let r := 8 * (n + 4)
  let q := 9 * (n + 3)
  2 * (q * ((n + 1) * (n + 2) + (2 * r * a + (2 * r + 1) * (r + 1))) + 0) + 0

end Costs

variable {α β S : Type} {n w a : Nat}

def Bounded (C : Builder α β w) (b : Nat) : Prop := ∀ wire, (C wire).Fits b

theorem negate_bounded (C : Builder α β w) (h : Bounded C a) :
    Bounded (negate C) (negCost w a) :=
  fun wire => static_fits wire (fun _ => C) _ (fun _ => h)
    (fun t => direct_fits (.neg (.input (t 0))) (b := 2) le_rfl)

theorem amplify_bounded (C : S → Wires α n → Builder α β w) (h : ∀ s v, Bounded (C s v) a)
    (tapes : AmplifiedSeed S n) (v : Wires α n) :
    Bounded (amplify C tapes v) (staticCost (2 * rounds n) w a (voteCost (rounds n))) :=
  fun wire => static_fits wire (fun i => C (tapes i) v) votes (fun i => h (tapes i) v) votes_fits

theorem isolate_bounded (C : Wires α n → Builder α β w) (h : ∀ v, Bounded (C v) a) (tape : BatchTape n) :
    Bounded (isolate C tape)
      (staticCost (Slots n) (n + w) (1 + (hashCost n + a)) (1 + (1 + Slots n * 1))) := by
  intro wire
  unfold isolate staticCost
  apply static_fits
  · intro i bits
    exact conjunction_fits (hash_fits _ _ _) (h _ _)
  · intro t
    exact direct_fits _ (size_any_le _ 1 fun _ => le_rfl)

theorem existential_bounded (C : S → Wires α n → Builder α β w) (h : ∀ s v, Bounded (C s v) a)
    (tape : AmplifiedSeed S n × DoubleTape n) : Bounded (existential C tape) (exCost n w a) := by
  intro wire
  unfold existential
  exact static_fits wire _ _ (fun _ => isolate_bounded _ (amplify_bounded C h tape.1) _)
    (fun t => direct_fits (.either (.input (t 0)) (.input (t 1))) (b := 3) (by simp))

theorem universal_bounded (C : S → Wires α n → Builder α β w) (h : ∀ s v, Bounded (C s v) a)
    (tape : AmplifiedSeed S n × DoubleTape n) : Bounded (universal C tape) (allCost n w a) :=
  negate_bounded _ (existential_bounded _ (fun s v => negate_bounded _ (h s v)) tape)

theorem query_length (C : Network (Fin n) β) (order : Numbering β) (h : C.Fits a) :
    let u := n + order.width
    (C.query order).length ≤ 2 * u + 4 + (5 + u) * (1 + (a + a)) := by
  let u := n + order.width
  have hs : (C.formula order).size ≤ 1 + (a + a) := by
    unfold formula
    erw [rename_inputs_size, size_both]
    exact Nat.add_le_add_left (Nat.add_le_add h.1 h.2) _
  have hf := (formula_lengths (C.formula order)).2.trans (Nat.mul_le_mul_left _ hs)
  simp only [query, encodeParityCircuit, circuit, List.length_append, unary_length, encodeOfFormula_length]
  omega

end NPOracle.TodaExistential.Network
