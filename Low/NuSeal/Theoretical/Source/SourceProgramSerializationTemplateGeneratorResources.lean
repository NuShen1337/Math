import Theoretical.Source.SourceProgramSerializationTemplateGenerator
import Theoretical.Source.SourceProgramSerializationRecordExprBounds

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Structural resources for the fixed ordinary-bit generator -/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand GeneratorWiring

namespace Template

/-- The explicit recurrence charges each child generator once. -/
def generatorBudget {data : Nat} : {n k : Nat} → Template data n k → Nat
  | _, _, .fixed _ => 3
  | n, k, .choose test yes no => test.gates + (generatorBudget yes + generatorBudget no) +
      (3 + recordLength n k (yes.capacity+no.capacity) * 4)
  | n, r, .comp (k := k) a b => generatorBudget a + generatorBudget b +
      (3 + recordLength n r (a.capacity+b.capacity) * composeCost k a.capacity b.capacity 0 0)
  | n, _, .fanout (k := k) (r := r) a b => generatorBudget a + generatorBudget b +
      (3 + recordLength n (k+r) (a.capacity+b.capacity) * composeCost n a.capacity b.capacity 0 0)
  | r, k, .relabel (n := n) a _ => generatorBudget a +
      (3 + recordLength r k a.capacity * ((n+a.capacity)*5))
  | _, _, .mapOutput a _ => generatorBudget a + 3

theorem generator_gates_le_budget {data n k : Nat} (seed : Fin data) (t : Template data n k) :
    (t.generator seed).gates ≤ t.generatorBudget := by
  induction t with
  | fixed c =>
      simpa only [generator, generatorBudget, Nat.mul_zero, Nat.add_zero] using
        RecordExpr.compile_gates_le (RecordExpr.constant (input := data+2) (encodeCircuit c c.gates))
          seed 0 (RecordExpr.constant_bounded _)
  | choose test yes no hy hn =>
      simp only [generator, generatorBudget, Circuit.gates_comp, Circuit.gates_fanout]
      apply Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add hy hn) test.gates)
      apply RecordExpr.compile_gates_le
      simpa only [condition_cost, Nat.mul_zero, Nat.zero_add] using
        chooseExpr_bounded (condition _ _ _ _) (yesVars _ _ _ _) (noVars _ _ _ _)
          (show (condition _ _ _ _).cost ≤ 0 from le_refl 0)
          (yesVars_bounded _ _ _ _) (noVars_bounded _ _ _ _)
  | comp a b ha hb =>
      simp only [generator, generatorBudget, Circuit.gates_comp, Circuit.gates_fanout]
      apply Nat.add_le_add (Nat.add_le_add ha hb)
      apply RecordExpr.compile_gates_le
      exact composeExpr_bounded _ _ (leftVars_bounded _ _ _ _) (rightVars_bounded _ _ _ _)
  | fanout a b ha hb =>
      simp only [generator, generatorBudget, Circuit.gates_comp, Circuit.gates_fanout]
      apply Nat.add_le_add (Nat.add_le_add ha hb)
      apply RecordExpr.compile_gates_le
      simpa only [Nat.zero_add] using
        fanoutExpr_bounded _ _ (leftVars_bounded _ _ _ _) (rightVars_bounded _ _ _ _)
  | relabel a f ha =>
      simp only [generator, generatorBudget, Circuit.gates_comp]
      apply Nat.add_le_add ha
      apply RecordExpr.compile_gates_le
      simpa only [Nat.zero_add] using relabelExpr_bounded _ (unaryVars_bounded _ _ _) f
  | mapOutput a f ha =>
      simp only [generator, generatorBudget, Circuit.gates_comp]
      apply Nat.add_le_add ha
      simpa only [Nat.mul_zero, Nat.add_zero] using
        RecordExpr.compile_gates_le _ _ 0 (mapOutputExpr_bounded _ (unaryVars_bounded _ _ _) f)

/-- One polynomial envelope for every local record assembler. -/
def generatorNodeBudget (S : Nat) : Nat := 1000*(S+1)^5

theorem generatorNodeBudget_three (S : Nat) : 3 ≤ generatorNodeBudget S := by
  unfold generatorNodeBudget
  ring_nf
  omega

theorem generatorNodeBudget_assembly {n k cap cost S : Nat}
    (hn : n ≤ S) (hk : k ≤ S) (hc : cap ≤ S)
    (he : cost ≤ 64*(S+1)^3) :
    3 + recordLength n k cap * cost ≤ generatorNodeBudget S := by
  calc
    _ ≤ 3 + (7*(S+1)^2) * (64*(S+1)^3) := by
      gcongr
      exact recordLength_uniform hn hk hc
    _ ≤ generatorNodeBudget S := by unfold generatorNodeBudget; ring_nf; omega

/-- Structural induction shares child computations and charges public tests once. -/
theorem generatorBudget_le_ambient {data n k : Nat} (t : Template data n k)
    (S : Nat) (ht : t.size ≤ S) : t.generatorBudget ≤ t.size * generatorNodeBudget S := by
  induction t with
  | fixed c =>
      simp only [generatorBudget]
      calc
        3 ≤ generatorNodeBudget S := generatorNodeBudget_three S
        _ ≤ (fixed c : Template data _ _).size * generatorNodeBudget S := by
          conv_lhs => rw [← one_mul (generatorNodeBudget S)]
          apply Nat.mul_le_mul_right
          simp only [size]
          omega
  | @choose n k test yes no hy hn =>
      have hys : yes.size ≤ S := by simp only [size] at ht; omega
      have hns : no.size ≤ S := by simp only [size] at ht; omega
      have hc : yes.capacity+no.capacity ≤ S := by
        have := yes.capacity_le_size
        have := no.capacity_le_size
        simp only [size] at ht
        omega
      have ha : 3+recordLength n k (yes.capacity+no.capacity)*4 ≤ generatorNodeBudget S := by
        apply generatorNodeBudget_assembly (by simp only [size] at ht; omega)
          (by simp only [size] at ht; omega) hc
        ring_nf
        omega
      have htest : test.gates ≤ test.gates * generatorNodeBudget S := by
        have := generatorNodeBudget_three S
        calc
          test.gates = test.gates * 1 := by omega
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      simp only [generatorBudget]
      calc
        _ ≤ test.gates*generatorNodeBudget S +
            (yes.size*generatorNodeBudget S + no.size*generatorNodeBudget S) +
            generatorNodeBudget S :=
          Nat.add_le_add (Nat.add_le_add htest (Nat.add_le_add (hy hys) (hn hns))) ha
        _ = (1+test.gates+yes.size+no.size)*generatorNodeBudget S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [size]; omega)
  | @comp n k r a b ha hb =>
      have has : a.size ≤ S := by simp only [size] at ht; omega
      have hbs : b.size ≤ S := by simp only [size] at ht; omega
      have hac := a.capacity_le_size
      have hbc := b.capacity_le_size
      have haar := a.arities_le_size
      have hbar := b.arities_le_size
      have hlocal : 3+recordLength n r (a.capacity+b.capacity)*composeCost k a.capacity b.capacity 0 0
          ≤ generatorNodeBudget S := by
        apply generatorNodeBudget_assembly (by omega) (by omega)
          (by simp only [size] at ht; omega)
        exact composeCost_zero_uniform (by omega) (by omega) (by omega)
      simp only [generatorBudget]
      calc
        _ ≤ a.size*generatorNodeBudget S + b.size*generatorNodeBudget S + generatorNodeBudget S :=
          Nat.add_le_add (Nat.add_le_add (ha has) (hb hbs)) hlocal
        _ = (1+a.size+b.size)*generatorNodeBudget S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [size]; omega)
  | @fanout n k r a b ha hb =>
      have has : a.size ≤ S := by simp only [size] at ht; omega
      have hbs : b.size ≤ S := by simp only [size] at ht; omega
      have hac := a.capacity_le_size
      have hbc := b.capacity_le_size
      have haar := a.arities_le_size
      have hbar := b.arities_le_size
      have hlocal : 3+recordLength n (k+r) (a.capacity+b.capacity)*composeCost n a.capacity b.capacity 0 0
          ≤ generatorNodeBudget S := by
        apply generatorNodeBudget_assembly (by omega)
          (by simp only [size] at ht; omega) (by simp only [size] at ht; omega)
        exact composeCost_zero_uniform (by omega) (by omega) (by omega)
      simp only [generatorBudget]
      calc
        _ ≤ a.size*generatorNodeBudget S + b.size*generatorNodeBudget S + generatorNodeBudget S :=
          Nat.add_le_add (Nat.add_le_add (ha has) (hb hbs)) hlocal
        _ = (1+a.size+b.size)*generatorNodeBudget S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [size]; omega)
  | @relabel n k r a f ha =>
      have has : a.size ≤ S := by simp only [size] at ht; omega
      have hac := a.capacity_le_size
      have haar := a.arities_le_size
      have hlocal : 3+recordLength r k a.capacity*((n+a.capacity)*5) ≤ generatorNodeBudget S := by
        apply generatorNodeBudget_assembly (by simp only [size] at ht; omega)
          (by omega) (by omega)
        calc
          (n+a.capacity)*5 ≤ (S+S)*5 := by omega
          _ ≤ 64*(S+1)^3 := by ring_nf; omega
      simp only [generatorBudget]
      calc
        _ ≤ a.size*generatorNodeBudget S + generatorNodeBudget S := Nat.add_le_add (ha has) hlocal
        _ = (1+a.size)*generatorNodeBudget S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [size]; omega)
  | @mapOutput n k r a f ha =>
      have has : a.size ≤ S := by simp only [size] at ht; omega
      simp only [generatorBudget]
      calc
        _ ≤ a.size*generatorNodeBudget S + generatorNodeBudget S :=
          Nat.add_le_add (ha has) (generatorNodeBudget_three S)
        _ = (1+a.size)*generatorNodeBudget S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [size]; omega)

/-- A public ambient polynomial bound, with no descriptor assignment in the cost. -/
theorem generator_gates_le_ambient {data n k : Nat} (seed : Fin data)
    (t : Template data n k) (S : Nat) (ht : t.size ≤ S) :
    (t.generator seed).gates ≤ t.size * (1000*(S+1)^5) :=
  (generator_gates_le_budget seed t).trans (generatorBudget_le_ambient t S ht)

/-- Every finite template has an explicit sixth-degree generator bound. -/
theorem generator_gates_le {data n k : Nat} (seed : Fin data) (t : Template data n k) :
    (t.generator seed).gates ≤ 1000*(t.size+1)^6 := by
  calc
    _ ≤ t.size * (1000*(t.size+1)^5) := generator_gates_le_ambient seed t t.size (Nat.le_refl _)
    _ ≤ (t.size+1) * (1000*(t.size+1)^5) := Nat.mul_le_mul_right _ (by omega)
    _ = 1000*(t.size+1)^6 := by ring

end Template
end NuSeal.SourceProgramSerialization
