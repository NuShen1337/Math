import Theoretical.Foundations.FiniteTestFormula.UnpackFields

/-! # Correctness of one raw clause read -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem read_tag_pair (u v : List Bool) (a b : Bool) :
    readTag (u ++ ([a,b] ++ v)) u.length = if a then 2 else if b then 1 else 0 := by
  rw [readTag,List.getElem?_append_right (l₁ := u) le_rfl,
    List.getElem?_append_right (l₁ := u) (by omega)]
  simp

theorem exact_packet {d : ℕ} (u v : List Bool) (c : Clause (Fin d)) :
    readPacket (u ++ (clauseCode c ++ v)) u.length = packet c := by
  cases c with
  | one i =>
    simp only [readPacket,packet,clauseCode,List.append_assoc,read_tag_pair]
    rw [← List.append_assoc]
    simpa using read_short (u ++ [false,false]) v i.val
  | plus i j k =>
    simp only [readPacket,packet,clauseCode,List.append_assoc,read_tag_pair]
    rw [← List.append_assoc]
    simpa using read_addition (u ++ [false,true]) v i.val j.val k.val
  | inv i j =>
    simp only [readPacket,packet,clauseCode,List.append_assoc,read_tag_pair]
    rw [← List.append_assoc]
    simpa using read_reciprocal (u ++ [true,false]) v i.val j.val

theorem packet_size {d : ℕ} (c : Clause (Fin d)) :
    (packet c).span = (clauseCode c).length := by
  cases c <;> simp [Packet.span,packet,clauseCode,unit_length] <;> omega

end BoundaryDomains.Bounded
