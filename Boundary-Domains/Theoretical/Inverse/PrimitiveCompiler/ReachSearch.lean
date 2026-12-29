import Statement.Inverse.CounterCode.ComputeData
import Theoretical.Inverse.PrimitiveCompiler.PrimitiveRecursion

/-! # Search the runtime coordinate while preserving the input vector -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ}
open Nat.Partrec Encodable
variable {c : Code}

theorem below_extend (ha : Below σ r) : Below (extend r σ) (r+1) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Nat.lt_succ_self r
  | succ i => exact (ha i).trans (Nat.lt_succ_self r)

theorem load_extend (hx : Loaded σ s x) (he : s r=i) : Loaded (extend r σ) s (i ::ᵥ x) := by
  intro a
  cases a using Fin.cases with
  | zero => rw [get_cons_zero]; exact he
  | succ a => rw [get_cons_succ]; exact hx a

theorem search_time {test : Args (n+1) → ℕ}
    (ha : Below σ r) (hx : Loaded σ s x) (hp : ComputesAt p (extend r σ) (r+1) test)
    (hm : ∀ j ≤ m, test (j ::ᵥ x)=0 ↔ j=m) :
    ∃ u, Does (.seq (clear r) (.seq p (.loop (r+1) (.seq (bump r) p)))) s u ∧
      Keeps r s u ∧ u r=m := by
  let I (j : ℕ) (t : File) := Keeps r s t ∧ t r=j ∧ t (r+1)=test (j ::ᵥ x)
  have hb : Keeps r s (write s r 0) := (Keeps.refl _ _).written le_rfl _
  obtain ⟨u,hu,hk,he⟩ := hp _ _ (load_extend (hx.keep ha hb) (here _ _ _))
  have h₀ : I 0 u := ⟨hb.trans (hk.weaken (by omega)),
    (hk r (by omega)).trans (here _ _ _),he⟩
  have guard (j : ℕ) (hj : j ≤ m) (t : File) (ht : I j t) : t (r+1)=0 ↔ j=m := by
    rw [ht.2.2,hm j hj]
  have hs (j : ℕ) (_ : j<m) (t : File) (ht : I j t) :
      ∃ v, Does (.seq (bump r) p) t v ∧ I (j+1) v := by
    have hr : write t r (t r+1) r = j+1 := (here _ _ _).trans (congrArg Nat.succ ht.2.1)
    have hb' := ht.1.written le_rfl (t r+1)
    obtain ⟨v,hv,hi,hv'⟩ := hp _ _ (load_extend (hx.keep ha hb') hr)
    exact ⟨v,(up _ _).seq hv,hb'.trans (hi.weaken (by omega)),
      (hi _ (by omega)).trans hr,hv'⟩
  obtain ⟨v,hv,hi⟩ := complete_loop guard hs h₀
  exact ⟨v,(reset s r).seq (hu.seq hv),hi.1,hi.2.1⟩

end BoundaryDomains.Counter
