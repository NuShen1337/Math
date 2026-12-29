import Theoretical.Inverse.Balance.Trim
import Statement.Inverse.Programs.ProgramData

/-! # Splitting any projection into prescribed orthogonal pieces -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem split_piece (P : Square d) (hp : IsProjection P) (c : V → ℕ)
    (s : Finset V) (hc : ∑ v ∈ s, c v ≤ P.rank) :
    ∃ Q : Table V d, (∀ i ∈ s, IsProjection (Q i) ∧ P*Q i=Q i ∧ (Q i).rank=c i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q i*Q j=0 := by
  induction s using Finset.induction_on generalizing P with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at hc
    obtain ⟨A,hA,he,hr⟩ := Compiler.take_rank hp (show c a ≤ P.rank by omega)
    have hB := hp.diff hA he
    have hl := Compiler.remove_rank hp hA he
    obtain ⟨Q,hq,hh⟩ := ih (P-A) hB (by omega)
    have hv (i : V) (hi : i ∈ s) : P*Q i = Q i ∧ A*Q i = 0 := by
      have h := (hq i hi).2.1
      constructor
      · rw [← h,← Matrix.mul_assoc,mul_sub,hp.idem,he]
      · rw [← h,← Matrix.mul_assoc,mul_sub,hp.reverse hA he,hA.idem,sub_self,zero_mul]
    refine ⟨fun i => if i=a then A else Q i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · subst i
        exact ⟨hA,he,hr⟩
      · rename_i h
        have hs := (mem_insert.mp hi).resolve_left h
        exact ⟨(hq i hs).1,(hv i hs).1,(hq i hs).2.2⟩
    · intro i hi j hj hij
      dsimp only
      split <;> split
      · grind
      · rename_i h h'
        exact (hv j ((mem_insert.mp hj).resolve_left h')).2
      · rename_i h h'
        have hs := (mem_insert.mp hi).resolve_left h
        exact Compiler.reverse_zero hA (hq i hs).1 (hv i hs).2
      · rename_i h h'
        exact hh i ((mem_insert.mp hi).resolve_left h) j ((mem_insert.mp hj).resolve_left h') hij

end BoundaryDomains.Minimum
