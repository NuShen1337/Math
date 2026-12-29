import Theoretical.Foundations.PrimeProgram.EvaluatePrime
import Theoretical.Foundations.Costs.OptimalCut

/-! # The rank numerator counts the weighted residuals with multiplicity -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

variable [NeZero p] {X : BoundaryDomains.Table (PrimeKey p) d}

theorem prime_numerator (h : Feasible .complex X) :
    numerator (primeList p) 0 X = primeCost (primeRead h) (X none) := by
  have hm (k i g l) :
      (eval X (primeList p (.inl (k,i,g,l)))).rank = charge (primeRead h i) g l := by
    rw [prime_multiplication h]
    rfl
  have hq (u : Unit) :
      eval X (primeList p (.inr (.inr u))) = quartic (X none) := prime_quartic_test X
  rw [numerator,Fintype.sum_sum_type,Fintype.sum_sum_type,primeCost]
  simp only [Fintype.sum_prod_type,badCount_at_zero,hm,prime_word_test h,hq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Fintype.card_unit,smul_eq_mul,one_mul,
    Fin.sum_univ_three,mass,add_assoc]

theorem prime_constant_cost :
    primeCost (p:=p) (d:=d) (fun _ _ => 1) 1 = d := by
  have hw (w : List (Symbol p)) : readWord (fun _ _ => (1 : (Sq d)ˣ)) w = 1 := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      unfold readWord at *
      rw [List.map_cons,List.prod_cons,ih]
      simp [evaluate]
  have hf : quartic (1 : Sq d) = -1 := by
    simp only [quartic,one_pow]
    abel
  simp [primeCost,primePhase,hw,mass,charge,gap,hf]
  rw [Matrix.rank_of_isUnit (-1 : Sq d) isUnit_one.neg,Fintype.card_fin]

end BoundaryDomains.RootTable
