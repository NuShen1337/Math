import Statement.Foundations.GroupProgram.GroupLists
import Paper.Inverse.Paths.GateSheet

/-! # The actual short lists of Volume I fit on eleven axes -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem power_row (b n : ℕ) :
    ∃ p : Row (Register b n), ∀ {m : ℕ} (X : BoundaryDomains.Table (Register b n) m),
      p.value X = eval X (fiveTerms b n) := by
  let v : Fin 5 → Atom (Register b n) :=
    ![power b n 3,.neg (power b n 2),.neg (power b n 1),.neg (power b n 0),.one]
  refine ⟨⟨5,by decide,fun i => [v i],fun _ => by simp,by simp⟩,?_⟩
  intro m X
  change (∑ i : Fin 5, signedProduct X [v i]) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,signedProduct,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,add_zero]
  rfl

theorem occurrence_rows (a b n : ℕ) (w : Text) (j : Test a b n) :
    ∃ p : Row (Register b n), ∀ {m : ℕ} (X : BoundaryDomains.Table (Register b n) m),
      p.value X = eval X (tests a b n w j) := by
  rcases j with ⟨_,i,g,h⟩ | ⟨i,k⟩ | k | ⟨⟩
  · exact gate_row (prodTest b n i g h)
  · exact gate_row (wordTest n w i k)
  · exact gate_row (powerTest b n k)
  · exact power_row b n

theorem main_rows (a b : ℕ) :
    ∃ p : Test a b 718 → Row (Register b 718),
      ∀ j, ∀ {m : ℕ} (X : BoundaryDomains.Table (Register b 718) m),
        (p j).value X = eval X (mainTests a b j) := by
  choose p hp using occurrence_rows a b 718 (mainWord Order)
  exact ⟨p,hp⟩

end BoundaryDomains.RootTable
