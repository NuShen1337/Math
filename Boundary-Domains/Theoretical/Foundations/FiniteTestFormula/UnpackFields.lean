import Statement.Foundations.FiniteTestFormula.PacketData
import Theoretical.Foundations.FiniteTestFormula.HeaderScan

/-! # Reading one, two and three unary fields after the tag -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem read_head (p v : List Bool) (n : ℕ) :
    unaryAt (p ++ (unitCode n ++ v)) p.length = n := by
  rw [← List.append_assoc,read_after]

theorem tail_field (p v : List Bool) (i j : ℕ) :
    unaryAt (p ++ (unitCode i ++ (unitCode j ++ v))) (p.length+(i+1)) = j := by
  rw [← List.append_assoc,← unit_length i,← List.length_append,read_head]

theorem last_field (p v : List Bool) (i j k : ℕ) :
    unaryAt (p ++ (unitCode i ++ (unitCode j ++ (unitCode k ++ v))))
      (p.length+(i+1)+(j+1)) = k := by
  rw [← List.append_assoc,← unit_length i,← List.length_append,tail_field]

theorem read_short (p v : List Bool) (i : ℕ) :
    readBody (p ++ (unitCode i ++ v)) 0 p.length = ⟨0,i,0,0⟩ := by
  simp only [readBody,read_head]
  rfl

theorem read_reciprocal (p v : List Bool) (i j : ℕ) :
    readBody (p ++ (unitCode i ++ (unitCode j ++ v))) 2 p.length = ⟨2,i,j,0⟩ := by
  simp only [readBody,read_head,tail_field]
  rfl

theorem read_addition (p v : List Bool) (i j k : ℕ) :
    readBody (p ++ (unitCode i ++ (unitCode j ++ (unitCode k ++ v)))) 1 p.length =
      ⟨1,i,j,k⟩ := by
  simp only [readBody,read_head,tail_field,last_field]
  rfl

end BoundaryDomains.Bounded
