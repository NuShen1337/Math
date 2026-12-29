import Statement.Inverse.Shortening.EightData
import Theoretical.Inverse.Averages.GateEval

/-! # Eight signed letters suffice, including the empty word -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem length_bound (g : Gate V) : charged g.letters ≤ 8 := by
  cases g <;> simp [Gate.letters,charged]

theorem one_product (g : Gate V) (w : List (Atom V)) (hw : w ∈ g.letters) :
    1 ≤ w.length ∧ w.length ≤ 2 := by
  cases g <;> simp only [Gate.letters,List.mem_cons,List.not_mem_nil,or_false] at hw
  · rcases hw with rfl|rfl <;> simp
  · rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · rcases hw with rfl|rfl <;> simp

theorem row_identity (g : Gate V) (X : Table V d) :
    rowValue X g.letters = eval X g.term := by
  cases g with
  | record z x y =>
    simp [Gate.letters,rowValue,atom_neg,record_value,sub_eq_add_neg]
  | root p =>
    simp [Gate.letters,rowValue,Gate.term,pairExpr,eval,Atom.read]
  | mean p q r =>
    have e (p : Duo V) : eval X (pairExpr p) = p.1.read X + p.2.read X := rfl
    simp only [Gate.letters,rowValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      List.sum_cons,List.sum_nil,Matrix.mul_one,atom_neg,Gate.term,eval,e,Rat.cast_neg,
      Rat.cast_one,Rat.cast_ofNat,neg_smul,one_smul,Matrix.neg_mul,Matrix.one_mul,
      Matrix.add_mul,two_smul]
    abel

end BoundaryDomains.Short
