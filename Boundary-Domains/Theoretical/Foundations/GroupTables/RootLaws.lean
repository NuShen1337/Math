import Statement.Foundations.Groups.RootData

/-! # Products, commutators and orders of the local tables -/

noncomputable section
namespace BoundaryDomains.RootTable

open Finset
open Forms LocalRepair RankCost

variable {p : ℕ}

theorem bracket_zero (x : Slot p) : bracket x 0 = 0 := by
  funext ⟨a,b,r,s⟩
  simp [bracket]

theorem zero_bracket (x : Slot p) : bracket 0 x = 0 := by
  funext ⟨a,b,r,s⟩
  simp [bracket]

theorem bracket_add (x y z : Slot p) : bracket x (y+z) = bracket x y + bracket x z := by
  funext ⟨a,b,r,s⟩
  simp only [bracket,Pi.add_apply]
  ring

theorem mul_rule (a b : LocalTable p) :
    a*b = ⟨a.x+b.x,a.y+b.y,a.z+b.z+bracket a.x b.y⟩ := by
  rfl

theorem left_apply (x : Slot p) : left p (Multiplicative.ofAdd x) = ⟨x,0,0⟩ := by
  rfl

theorem right_apply (y : Slot p) : right p (Multiplicative.ofAdd y) = ⟨0,y,0⟩ := by
  rfl

theorem central_add (a b : Centre p) : central (a+b) = central a * central b := by
  simp [mul_rule,central,zero_bracket]

theorem central_comm (z : Centre p) (g : LocalTable p) :
    central z * g = g * central z := by
  simp only [mul_rule,central,zero_bracket,bracket_zero,zero_add,add_zero]
  rw [add_comm z]

theorem commute_pair (x y : Slot p) :
    left p (Multiplicative.ofAdd x) * right p (Multiplicative.ofAdd y) *
      left p (Multiplicative.ofAdd (-x)) * right p (Multiplicative.ofAdd (-y)) =
        central (bracket x y) := by
  simp only [left_apply,right_apply,mul_rule,zero_bracket,bracket_zero,add_zero,
    zero_add,add_neg_cancel,central]

theorem switch_pair (x y : Root p) :
    right p y * left p x = left p x * right p y * switchMap p y x := by
  change LocalTable.mk (0+x.toAdd) (y.toAdd+0) (0+0+bracket 0 0) =
    LocalTable.mk (x.toAdd+0+0) (0+y.toAdd+0)
      (0+0+bracket x.toAdd y.toAdd + -bracket x.toAdd y.toAdd + bracket (x.toAdd+0) 0)
  simp only [bracket_zero,add_zero,zero_add,add_neg_cancel]

theorem decompose_table (g : LocalTable p) :
    right p (Multiplicative.ofAdd g.y) * left p (Multiplicative.ofAdd g.x) * central g.z = g := by
  simp [mul_rule,right_apply,left_apply,central,bracket_zero]

theorem single_entry (a b : Fin 2) (r s : Fin 5) (t : ZMod p) :
    bracket (Pi.single (a,0,r) t) (Pi.single (0,b,s) 1) = Pi.single (a,b,r,s) t := by
  funext ⟨i,j,k,l⟩
  simp [bracket,Pi.single_apply]
  by_cases h : i=a <;> by_cases h' : k=r <;> simp [h,h']

theorem entry_count : Fintype.card Entry = 20 := by
  simp [Entry]

theorem mark_count : Fintype.card Marks = 40 := by
  simp [Marks]

theorem root_count [NeZero p] : Fintype.card (Root p) = p^20 := by
  simp [Root,Slot,ZMod.card]

theorem table_count [NeZero p] : Fintype.card (LocalTable p) = p^140 := by
  rw [Fintype.card_congr (coordinates p)]
  have hc : Fintype.card TensorEntry = 100 := by simp [TensorEntry]
  simp only [Fintype.card_prod,Slot,Centre,Fintype.card_fun,Fintype.card_fin,ZMod.card,hc]
  rw [← pow_add,← pow_add]

end BoundaryDomains.RootTable
