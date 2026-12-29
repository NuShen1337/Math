import Theoretical.Foundations.FiniteTestCompiler.UniqueNumber
import Theoretical.Foundations.FiniteTestPrinting.PrintCover

/-! # Packing two optional registers and a disjoint clause range -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

theorem edge_block (i j : Option (Fin d)) :
    optionNumber j + (d+1)*optionNumber i < (d+1)*(d+1) :=
  packed_bound (option_range j) (option_range i)

theorem read_first (i j : Option (Fin d)) :
    (optionNumber j + (d+1)*optionNumber i) / (d+1) = optionNumber i := by
  rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt (option_range j),zero_add]

theorem read_second (i j : Option (Fin d)) :
    (optionNumber j + (d+1)*optionNumber i) % (d+1) = optionNumber j := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (option_range j)]

theorem tests_size (p : Inversion) :
    Fintype.card (TestsOf p) = (p.vars+1)*(p.vars+1) + (p.count+1) := by
  simp only [TestsOf,Index,FiniteTest.Test,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin]

theorem ordinal_lt (p : Inversion) (a : TestsOf p) :
    ordinal p a < Fintype.card (TestsOf p) := by
  rw [tests_size]
  rcases a with ⟨i,j⟩|i
  · exact (edge_block i j).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left (option_range i) _

end BoundaryDomains.Bounded
