import Statement.Foundations.FiniteTestLoops.LoopKnown
import Theoretical.Foundations.FiniteTestLoops.LoopParam

/-! # Lookup in any fixed finite table -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {I J : Type} {v : A → I} {w : A → J}

theorem Known.const (i : I) : Known S (fun _ => i) := by
  intro j
  exact (Test.bool (decide (i = j))).ext (fun _ => by simp)

theorem Known.up (hv : Known S v) : Known (extend S) (fun a => v a.1) :=
  fun i => (hv i).up

theorem Known.comp (hv : Known S v) (hf : Pull S T f) : Known T (fun b => v (f b)) :=
  fun i => (hv i).comp hf

theorem Known.branch [Finite I] (hv : Known S v) {r : I → A → Prop}
    (hr : ∀ i, Test S (r i)) : Test S (fun a => r (v a) a) := by
  apply (Test.fixed (r := fun a i => v a = i ∧ r i a) (fun i => (hv i).and (hr i))).ext
  intro a
  simp

theorem Known.lookup [Finite I] (hv : Known S v) {u : I → A → ℕ}
    (hu : ∀ i, Quick S (u i)) : Quick S (fun a => u (v a) a) := by
  let _ := Fintype.ofFinite I
  apply (Quick.sum_finset Finset.univ (u := fun a i => if v a = i then u i a else 0)
    (fun i => (hv i).ite (hu i) (.const 0))).ext
  intro a
  simp

theorem Known.map [Finite I] (hv : Known S v) (g : I → J) :
    Known S (fun a => g (v a)) := by
  intro j
  exact hv.branch (r := fun i _ => g i = j) (fun i => Known.const (g i) j)

theorem Known.pair (hv : Known S v) (hw : Known S w) : Known S (fun a => (v a,w a)) := by
  intro j
  exact ((hv j.1).and (hw j.2)).ext (fun a => by rw [Prod.ext_iff])

theorem Known.eq [Finite I] {u : A → I} (hv : Known S v) (hu : Known S u) :
    Test S (fun a => v a = u a) := by
  exact hv.branch (r := fun i a => i = u a) (fun i => (hu i).ext (fun _ => eq_comm))

theorem Quick.remainder (hx : Quick S x) {k : ℕ} (hk : 0 < k) :
    Known S (fun a => (⟨x a % k,Nat.mod_lt _ hk⟩ : Fin k)) := by
  intro i
  exact ((hx.mod (.const k)).eq (.const i.val)).ext (fun a => by rw [Fin.ext_iff])

end BoundaryDomains.Bounded
