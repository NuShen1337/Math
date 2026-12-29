import Statement.Foundations.Safe.SafeClass
import Theoretical.Foundations.EffectiveGraphs.GraphJoin
import Theoretical.Foundations.EffectiveGraphs.RepeatRun

/-! # Effective branches, shifts and reversed signals -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T : A → Graph} {u v : A → ℕ}

theorem Run.branch (ht : Run X T) (hu : Run X u) (hv : Run X v) (U : UnitGraph) :
    Run X (fun a => U.branch (T a) (u a) (v a)) := by
  exact (ht.union ((Run.const U.graph).copies hu)).join hv.empty

theorem Run.mass (ht : Run X T) (hu : Run X u) (U : UnitGraph) :
    Run X (fun a => U.mass (T a) (u a)) := by
  exact hu.nadd (ht.order.succ.nmul (.const U.cap))

theorem Run.raise (ht : Run X T) (hu : Run X u) (U : UnitGraph) :
    Run X (fun a => U.raise (T a) (u a)) := by
  exact ht.branch ht.order.succ (ht.mass hu U) U

theorem Run.reverse (ht : Run X T) (hu : Run X u) (U : UnitGraph) :
    Run X (fun a => U.reverse (T a) (u a)) := by
  exact (ht.union (.const (Graph.empty U.cap))).join ((Run.const U.graph).union hu.empty)

theorem UnitGraph.size_room (U : UnitGraph) (H : Graph) (p : ℕ) :
    0 < (H.n+1) ∧ 0 < U.mass H p ∧ H.n + (H.n+1)*(U.cap-1) ≤ U.mass H p := by
  have hb := U.values.1
  unfold mass
  rw [Nat.mul_sub, Nat.mul_one]
  have h := Nat.mul_le_mul_left (H.n + 1) hb
  omega

theorem UnitGraph.in_zone (U : UnitGraph) (H : Graph) (p : ℕ) : U.zone (U.raise H p) := by
  obtain ⟨hk,hm,hs⟩ := U.size_room H p
  exact ⟨H,_,_,hk,hm,hs,⟨RelIso.refl _⟩⟩

end BoundaryDomains.Effective
