import Theoretical.Machines.Core.RawNatCompareTMModel
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.RawNatCompareTM

open Turing StateTransition BinaryWord ThresholdEncoding

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

private theorem widen {a b : Cfg} {m n : Nat} (h : Runs a b m) (le : m ≤ n) : Runs a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private def move (right : Bool) (bits rev : List Bool) (t : Tapes) : Tapes :=
  if right then {t with right := bits,lowRight := rev} else {t with left := bits,lowLeft := rev}

private def next (right : Bool) : Label := if right then .compare else .reverse true

local macro "compare_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,config,jump,final,move,next,Function.update,Option.isSome,
    Option.getD,List.headD] <;> congr <;> funext k <;> cases k <;> rename_i b <;> cases b <;> rfl)

private theorem reverse_cell (right b : Bool) (bits rev : List Bool) (t : Tapes) :
    step (config (some (.reverse right)) true (move right (b::bits) rev t)) =
      some (config (some (.reverse right)) true (move right bits (b::rev) t)) := by cases right <;> compare_step

private theorem reverse_end (right : Bool) (rev : List Bool) (t : Tapes) :
    step (config (some (.reverse right)) true (move right [] rev t)) =
      some (config (some (next right)) true (move right [] rev t)) := by cases right <;> compare_step

private theorem reverse_run (right : Bool) (bits rev : List Bool) (t : Tapes) :
    Runs (config (some (.reverse right)) true (move right bits rev t))
      (config (some (next right)) true (move right [] (bits.reverse++rev) t)) (bits.length+1) := by
  induction bits generalizing rev with
  | nil => exact one (reverse_end right rev t)
  | cons b bits ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (bits.length+1)] using follow (one (reverse_cell right b bits rev t)) (ih (b::rev))

private def compareFrom (le : Bool) (left right : List Bool) : Cfg :=
  config (some .compare) le {lowLeft := left,lowRight := right}

private theorem more (le : Bool) (left right : List Bool) (live : left ≠ [] ∨ right ≠ []) :
    step (compareFrom le left right) = some (compareFrom (extend le (left.headD false) (right.headD false)) left.tail right.tail) := by
  unfold compareFrom
  cases left <;> cases right
  case nil.nil => simp at live
  all_goals compare_step

private theorem end_compare (le : Bool) : step (compareFrom le [] []) = some (final le) := by
  unfold compareFrom
  compare_step

private def answer (prior : Bool) (x y : Nat) : Bool := if x < y then true else if y < x then false else prior

private def digitValue (b : Bool) : Nat := if b then 1 else 0

private theorem digit_step (previous p q : Bool) (a b : Nat) :
    answer previous (2*a+digitValue p) (2*b+digitValue q) = answer (extend previous p q) a b := by
  cases p <;> cases q <;> unfold answer extend digitValue <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] <;>
    (split <;> try split <;> try split <;> try split) <;> first | rfl | omega

private theorem pop_value (bits : List Bool) : littleValue bits = 2*littleValue bits.tail+digitValue (bits.headD false) := by
  cases bits <;> rfl

private theorem scan_compare (le : Bool) (left right : List Bool) : Runs (compareFrom le left right)
    (final (answer le (littleValue left) (littleValue right))) (left.length+right.length+1) := by
  by_cases stop : left = [] ∧ right = []
  · obtain ⟨rfl,rfl⟩ := stop
    exact one (end_compare le)
  · have live : left ≠ [] ∨ right ≠ [] := by tauto
    have first := one (more le left right live)
    have tail := scan_compare (extend le (left.headD false) (right.headD false)) left.tail right.tail
    have numerical : answer le (littleValue left) (littleValue right) =
        answer (extend le (left.headD false) (right.headD false)) (littleValue left.tail) (littleValue right.tail) := by
      conv_lhs => rw [pop_value left,pop_value right]
      exact digit_step _ _ _ _ _
    rw [numerical]
    exact widen (follow first tail) (by cases left <;> cases right <;> simp_all <;> omega)
  termination_by left.length+right.length
  decreasing_by cases left <;> cases right <;> simp_all; omega

private theorem answer_spec (x y : Nat) : answer true x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · by_cases s : x < y
    · simp [answer,h,s]
    · have same : x = y := by omega
      simp [answer,same]
  · have lt : y < x := by omega
    have notLt : ¬x < y := by omega
    simp [answer,h,lt,notLt]

/-- A finite comparison of two raw big-endian integers, including empty
words and arbitrary leading zero padding. Its time is linear in the input
tape lengths. -/
theorem run_compare (left right : List Bool) :
    Nonempty (EvalsToInTime machine.step (start left right)
      (some (final (decide (readNat left ≤ readNat right)))) (timeBound left.length right.length)) := by
  have p := reverse_run false left [] {right := right}
  have q := reverse_run true right [] {lowLeft := left.reverse}
  simp only [List.append_nil,move,next,Bool.false_eq_true,ite_false,ite_true] at p q
  have all := follow (follow p q) (scan_compare true left.reverse right.reverse)
  simp only [List.length_reverse,answer_spec,← readNat_little] at all
  have ticks (a b : Nat) : a+1+(b+1)+(a+b+1) = timeBound a b := by unfold timeBound; omega
  rw [ticks] at all
  exact all

end NPOracle.RawNatCompareTM
