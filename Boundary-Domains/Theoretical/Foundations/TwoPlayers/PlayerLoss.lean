import Statement.Foundations.TwoPlayers.TwoLists
import Theoretical.Foundations.GamePerfect.PerfectEvents

/-! # Separating the question lists preserves all rejected amplitudes -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem separate_joined (G : Arena m n) : separate (joinedQuestions G) := by
  refine ⟨Fin.addCases (fun _ => true) (fun _ => false),?_⟩
  intro x y
  cases x using Fin.addCases <;> cases y using Fin.addCases <;>
    simp only [joinedQuestions,Fin.addCases_left,Fin.addCases_right] <;> simp

theorem joined_vector_loss (G : Arena m n) (M N : Strategy (m+m) n d) (T : Square d) :
    (joinedQuestions G).vectorLoss M N T =
      G.vectorLoss (fun x => M (Fin.castAdd m x)) (fun y => N (Fin.natAdd m y)) T := by
  simp only [Arena.vectorLoss,Arena.amplitude,joinedQuestions,Fin.sum_univ_add,
    Fin.addCases_left,Fin.addCases_right,Rat.cast_zero,zero_mul,sum_const_zero,zero_add,add_zero]

theorem joined_measurement {M N : Strategy m n d} (hM : Measurement M) (hN : Measurement N) :
    Measurement (joinedPlayers M N) := by
  constructor
  · intro x
    cases x using Fin.addCases with
    | left i => simpa only [joinedPlayers,Fin.addCases_left] using hM.clique i
    | right i => simpa only [joinedPlayers,Fin.addCases_right] using hN.clique i
  intro x
  cases x using Fin.addCases with
  | left i => simpa only [joinedPlayers,Fin.addCases_left] using hM.full i
  | right i => simpa only [joinedPlayers,Fin.addCases_right] using hN.full i

theorem joined_consistent {M N : Strategy m n d} {T : Square d}
    (hM : ∀ x a, M x a * T = T * (M x a)ᵀ) (hN : ∀ x a, N x a * T = T * (N x a)ᵀ) :
    ∀ x a, joinedPlayers M N x a * T = T * (joinedPlayers M N x a)ᵀ := by
  intro x u
  cases x using Fin.addCases with
  | left i => simpa only [joinedPlayers,Fin.addCases_left] using hM i u
  | right i => simpa only [joinedPlayers,Fin.addCases_right] using hN i u

theorem joined_exact {M N : Strategy m n d} {T : Square d} (hl : G.vectorLoss M N T = 0) :
    (joinedQuestions G).vectorLoss (joinedPlayers M N) (joinedPlayers M N) T = 0 := by
  rw [joined_vector_loss]
  simpa only [joinedPlayers,Fin.addCases_left,Fin.addCases_right] using hl

theorem joined_soundness
    (hn : ∀ d, ∀ M N : Strategy m n d, Measurement M → Measurement N →
      ∀ T : Square d, T ≠ 0 → t ≤ G.vectorLoss M N T) :
    ∀ d, ∀ M N : Strategy (m+m) n d, Measurement M → Measurement N →
      ∀ T : Square d, T ≠ 0 → t ≤ (joinedQuestions G).vectorLoss M N T := by
  intro d M N hm hn' T ht
  rw [joined_vector_loss]
  exact hn _ _ _ ⟨fun _ => hm.clique _,fun _ => hm.full _⟩
    ⟨fun _ => hn'.clique _,fun _ => hn'.full _⟩ T ht

end BoundaryDomains.Effective
