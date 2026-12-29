import Theoretical.Foundations.FiniteTestFormula.PacketCorrect

/-! # The cursor follows the printed clause list -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem start_cursor (p : Inversion) : cursor p 0 = p.vars+1+(p.count+1) := by
  simp [cursor,headerWord,unit_length]

theorem split_header (p : Inversion) (j : ℕ) :
    inversionCode p = headerWord p j ++ ((List.ofFn p.clause).drop j).flatMap clauseCode := by
  conv_rhs => rw [headerWord,List.append_assoc,← List.flatMap_append,List.take_append_drop]
  rfl

theorem cursor_le (p : Inversion) (j : ℕ) : cursor p j ≤ (inversionCode p).length := by
  rw [split_header p j,List.length_append,cursor]
  exact Nat.le_add_right _ _

theorem cursor_hits (p : Inversion) {j : ℕ} (hj : j < p.count) :
    readPacket (inversionCode p) (cursor p j) = packet (p.clause ⟨j,hj⟩) := by
  have he : j < (List.ofFn p.clause).length := by simpa using hj
  rw [split_header p j,List.drop_eq_getElem_cons he,List.getElem_ofFn,List.flatMap_cons]
  exact exact_packet _ _ _

theorem cursor_succ (p : Inversion) {j : ℕ} (hj : j < p.count) :
    cursor p j + (readPacket (inversionCode p) (cursor p j)).span = cursor p (j+1) := by
  have he : j < (List.ofFn p.clause).length := by simpa using hj
  rw [cursor_hits p hj,packet_size]
  simp [cursor,headerWord,List.take_succ_eq_append_getElem he,List.flatMap_append,add_assoc]

end BoundaryDomains.Bounded
