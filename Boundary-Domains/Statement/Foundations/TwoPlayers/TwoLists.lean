import Statement.Foundations.GameCoding.GamePrinting
import Statement.Foundations.GamePerfect.VectorLoss

/-! # Two players on separate copies of the question alphabet -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

def joinedQuestions (G : Arena m n) : Arena (m+m) n where
  weight := Fin.addCases (fun x => Fin.addCases (fun _ => 0) (fun y => G.weight x y))
    (fun _ _ => 0)
  bad := Fin.addCases (fun x => Fin.addCases (fun _ _ _ => false) (fun y => G.bad x y))
    (fun _ _ _ _ => false)
  questions := Nat.add_pos_left G.questions _
  answers := G.answers
  nonneg := by
    intro x y
    cases x using Fin.addCases <;> cases y using Fin.addCases <;>
      simp only [Fin.addCases_left,Fin.addCases_right] <;> first | exact G.nonneg _ _ | exact le_rfl
  total := by
    simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,sum_const_zero,
      add_zero,zero_add]
    exact G.total

def joinedPlayers (M N : Strategy m n d) : Strategy (m+m) n d := Fin.addCases M N

def Games.separatePlayers (H : Games) : Games where
  questions e := H.questions e + H.questions e
  answers := H.answers
  arena e := joinedQuestions (H.arena e)

end BoundaryDomains.Effective
