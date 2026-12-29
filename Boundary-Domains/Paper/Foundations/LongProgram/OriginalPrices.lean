import Theoretical.Foundations.LongProgram.OriginalComparison
import Paper.Foundations.GroupProgram.RankCharges
import Paper.Foundations.GroupProgram.FirstPrice
import Paper.Foundations.GroupProgram.UnitPrice
import Theoretical.Foundations.GroupWitness.RealizeTests
import Paper.Foundations.Groups.VanishingAssignment

/-! # The rank floor and a single small-error tuple for both lists before shortening -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem original_prices (F : Coeff) (a b d : ℕ) :
    price F (originalTests a b) d 0 = price F (mainTests a b) d 0 := by
  exact original_comparison F a b d (main_length _)

theorem original_floor (F : Coeff) (hd : 0 < d) :
    0 < 1/(3+2*(wordConstant 720:ℝ)) ∧
    1/(3+2*(wordConstant 720:ℝ)) ≤ price F (originalTests 1 1) d 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨X,hx,he⟩ := price_attained F (originalTests 1 1) d 0
  have h : Feasible F (fun i : Register 1 718 => X (originalPort i)) := fun _ => hx _
  have hl := coarse_floor (read_links h) (read_identity h _) (read_identity h _)
    (read_identity h _) (hx none).1
  rw [← he,original_numerator 1 1 hx]
  simpa only [first_cost] using hl

theorem original_small (ht : 0 < t) :
    ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table OriginalVar d, Feasible .complex X ∧
      ∀ a b j, ‖eval X (originalTests a b j)‖ < t := by
  obtain ⟨d,hd,T,U,V,Z,h,hT,hU,hV,h0,hu,hz,he,hq,_,_⟩ := vanishing_assignment ht
  let Y (b : ℕ) := assignment b 718 (mainWord Order) T U V Z
  let X := Y 1 ∘ originalChoice 1 718
  have hw : (mainWord Order).length = 718+2 := main_length _
  have hy (b : ℕ) : Feasible .complex (Y b) := assignment_feasible _ _ _ hu hz
  have ht : X none = Z := assigned_target
  refine ⟨d,Nat.pos_of_ne_zero hd.out,X,fun _ => hy 1 _,fun a b => ?_⟩
  let i : OriginalTest a b := .inr (.inr ())
  have hi : eval X (originalTests a b i) = quartic Z := by rw [show i = .inr (.inr ()) from rfl,
    original_last,ht]
  refine uniform_test_bound _ _ i ?_ (hi.symm ▸ hq)
  apply le_antisymm
  · have hxy : X = Y b ∘ originalChoice b 718 := by
      funext u
      cases u <;> rfl
    rw [hi,hxy]
    refine (original_recovery a hw (hy b)).trans ?_
    have heq := assigned_price a b hw h hT hU hV hu Z
    rw [expense,h0,mul_zero,zero_add,wordError,tail_zero,← he,sub_self,rank_zero,
      mul_zero,zero_add] at heq
    exact heq.le
  · simp only [numerator,badCount_at_zero]
    exact Finset.single_le_sum (f := fun j => (eval X (originalTests a b j)).rank)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

end BoundaryDomains.RootTable
