import Statement.Inverse.CounterCode.PrimitiveData
import Theoretical.Inverse.CounterCode.SumCounters

/-! # Inputs remain available after a recursive call -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ}

theorem Loaded.keep (h : Loaded σ s x) (ha : Below σ r) (hk : Keeps r s t) :
    Loaded σ t x := fun i => (hk _ (ha i)).trans (h i)

theorem Below.weaken (h : Below σ r) (hr : r ≤ k) : Below σ k :=
  fun i => (h i).trans_le hr

theorem Loaded.head {τ : Fin (n+1) → ℕ} {v : Args (n+1)} (h : Loaded τ s v) :
    s (τ 0) = v.head := (h 0).trans (get_zero _)

theorem Loaded.tail {τ : Fin (n+1) → ℕ} {v : Args (n+1)} (h : Loaded τ s v) :
    Loaded (fun i => τ i.succ) s v.tail :=
  fun i => (h _).trans (get_tail_succ _ i).symm

theorem implements_zero : Implements (fun _ : Args 0 => 0) := by
  intro r a _
  exact ⟨clear r,fun s _ _ => ⟨_,reset s r,(Keeps.refl _ _).written le_rfl _,here _ _ _⟩⟩

theorem implements_get (i : Fin n) : Implements (fun x : Args n => x.get i) := by
  intro r a h
  refine ⟨duplicate (a i) r (r+1),fun s x hx => ?_⟩
  obtain ⟨t,ht,hk,he⟩ := copy_value s (h i)
  exact ⟨t,ht,hk,he.trans (hx i)⟩

theorem implements_succ : Implements (fun v : Args 1 => Nat.succ v.head) := by
  intro r a h
  refine ⟨.seq (duplicate (a 0) r (r+1)) (bump r),fun s v hv => ?_⟩
  obtain ⟨t,ht,hk,he⟩ := copy_value s (h 0)
  exact ⟨_,ht.seq (up t r),hk.written le_rfl _,(here _ _ _).trans
    (congrArg Nat.succ (he.trans hv.head))⟩

end BoundaryDomains.Counter
