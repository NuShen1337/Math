import Statement.Foundations.Saturation.AnswerTable

/-! # The partition and the different types of forbidden pair -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem Arena.partition (G : Arena m n) : HasPartition G.graph (m+1) := by
  refine ⟨cliqueNumber,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨none,rfl⟩
    | succ j => exact ⟨some (j,⟨0,G.answers⟩),rfl⟩
  · rintro (_|⟨x,a⟩) (_|⟨y,b⟩) hne he
    · exact (hne rfl).elim
    · exact ((Fin.succ_ne_zero _) he.symm).elim
    · exact ((Fin.succ_ne_zero _) he).elim
    · exact ⟨hne,.inl (.inl (Fin.succ_injective _ he))⟩

theorem Arena.row_edge (G : Arena m n) (x : Fin m) (hab : a ≠ b) :
    G.graph.Adj (some (x,a)) (some (x,b)) := by
  exact ⟨by simpa using hab,.inl (.inl rfl)⟩

theorem Arena.cross_edge (hx : x ≠ y) (h : G.rejects x y a b) :
    G.graph.Adj (some (x,a)) (some (y,b)) := by
  exact ⟨fun he => hx (congrArg Prod.fst (Option.some.inj he)),.inl (.inr h)⟩

theorem Arena.diagonal_edge (h : G.rejects x x a a) :
    G.graph.Adj (some (x,a)) none := by
  exact ⟨by simp,.inr h⟩

theorem volume_pos (m n : ℕ) : 0 < volume m n := by
  unfold volume
  positivity

theorem volume_card (m n : ℕ) : (Fintype.card (Node m n):ℝ) = volume m n := by
  simp [volume,Node]

theorem Arena.answers_le (G : Arena m n) : (n:ℝ) ≤ volume m n := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast G.questions
  unfold volume
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem Arena.two_rows (h : x ≠ y) : 2*(n:ℝ) ≤ volume m n := by
  have hm : 2 ≤ m := by
    have hne := Fin.val_ne_of_ne h
    have := x.isLt
    have := y.isLt
    omega
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold volume
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end BoundaryDomains.Saturation
