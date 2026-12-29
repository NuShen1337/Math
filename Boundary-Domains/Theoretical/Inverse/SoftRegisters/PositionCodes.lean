import Statement.Inverse.SoftReward.LabelAllocation

/-! # Disjointness of label slots, primary certificates and auxiliary rows -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem Game.len_pos (G : Game n q) (hn : 0 < n) : 0 < G.len := by
  unfold Game.len
  omega

theorem Game.label_inj (G : Game n q) : Function.Injective G.label :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val G.len) h)

theorem Game.check_inj (G : Game n q) : Function.Injective G.check := by
  intro a b he
  apply G.code.injective
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

theorem Game.pad_inj (G : Game n q) : Function.Injective G.pad := by
  intro a b he
  apply G.code.injective
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

theorem Game.label_check (i : Fin n) (a : G.cross) : G.label i ≠ G.check a := by
  intro he
  have h : i.val = n + (G.code a).val := congrArg Fin.val he
  omega

theorem Game.label_pad (i : Fin n) (a : G.cross) : G.label i ≠ G.pad a := by
  intro he
  have h : i.val = n + G.cross.card + (G.code a).val := congrArg Fin.val he
  omega

theorem Game.check_pad (a b : G.cross) : G.check a ≠ G.pad b := by
  intro he
  have h : n+(G.code a).val = n+G.cross.card+(G.code b).val := congrArg Fin.val he
  have := (G.code a).isLt
  omega

end BoundaryDomains.Payment
