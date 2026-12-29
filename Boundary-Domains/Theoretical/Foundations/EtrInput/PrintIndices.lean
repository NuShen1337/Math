import Theoretical.Foundations.EtrInput.ReadAddress
import Theoretical.Foundations.EtrInput.FlatRecords

/-! # The output has dense unary indices even for sparse binary names -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem column_code (j : ℕ) :
    Emit (extend (base write))
      (fun a => unitCode (address a.1 (slot a.1 (3*a.2+j))).val) := by
  have h : Quick (extend (base write)) (fun a => 3*a.2+j) :=
    ((Quick.const 3).mul Quick.index).add (.const j)
  exact emit_unit (quick_address Pull.up (read_slot Pull.up h))

theorem emit_clause :
    Emit (extend (base write)) (fun z =>
      if hj : z.2 < z.1.length then clauseCode (rename z.1 z.1[z.2]) else []) := by
  have ht := tag_at (row_position (p := Prod.fst) Pull.up Quick.index)
  have h₀ := column_code 0
  have h₁ := column_code 1
  have h₂ := column_code 2
  have hx := (Emit.literal [false,false]).append h₀
  have hy := (((Emit.literal [false,true]).append h₀).append h₁).append h₂
  have hz := ((Emit.literal [true,false]).append h₀).append h₁
  have he := Emit.ite (ht.eq (.const 0)) hx (Emit.ite (ht.eq (.const 1)) hy hz)
  apply (Emit.ite (Quick.index.lt read_count.up) he (Emit.literal [])).ext
  rintro ⟨p,j⟩
  dsimp only [extend,base,Tape.push,initial]
  by_cases h : j < p.length
  · rw [ite_eq_left h,dite_eq_left h]
    have h₀ := field_slot p ⟨j,h⟩ (by decide : 0 < 3)
    have h₁ := field_slot p ⟨j,h⟩ (by decide : 1 < 3)
    have h₂ := field_slot p ⟨j,h⟩ (by decide : 2 < 3)
    simp only [List.get_eq_getElem] at h₀ h₁ h₂
    simp only [h₀,h₁,h₂,write,present_record (f := rowWord) _ _ h,beginRow,start]
    generalize p[j] = c
    cases c <;> simp only [rowWord,tag,List.append_assoc,read_tag_pair]
    all_goals simp [rename,clauseCode,field]
  · rw [ite_eq_right h,dite_eq_right h]

theorem compact_emit : Emit (base write) (fun p => inversionCode (compact p)) := by
  have hh := (emit_unit (((Quick.const 3).mul read_count).succ)).append (emit_unit read_count)
  apply hh.append
  apply (Emit.blocks read_count emit_clause).ext
  intro p
  have he := flatten_prefix (fun c => clauseCode (rename p c)) p p.length
  rw [List.take_length] at he
  refine he.trans ?_
  change p.flatMap (fun c => clauseCode (rename p c)) =
    (List.ofFn (rename p ∘ List.get p)).flatMap clauseCode
  rw [← List.map_ofFn,List.ofFn_get,List.flatMap_map]

end BoundaryDomains.EtrInput
