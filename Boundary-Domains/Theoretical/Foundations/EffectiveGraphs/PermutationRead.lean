import Theoretical.Foundations.EffectiveGraphs.PermutationLaw
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # Uniform isomorphism testing by bounded search -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T U : A → Graph}

theorem Run.isomorphic (ht : Run X T) (hu : Run X U) :
    Computes X (fun a => Nonempty ((T a).G ≃g (U a).G)) := by
  let A' := ((A × ℕ) × ℕ) × ℕ
  have hs : Run X (fun z : A' => T z.1.1.1) := ht.comp Run.fst.left.left
  have hw : Run X (fun z : A' => U z.1.1.1) := hu.comp Run.fst.left.left
  have hx : Run X (fun z : A' => colour (U z.1.1.1).n z.1.1.2 z.1.2) :=
    (Run.fst.left.right.ndiv (hw.order.npow Run.fst.right)).nmod hw.order
  have hy : Run X (fun z : A' => colour (U z.1.1.1).n z.1.1.2 z.2) :=
    (Run.fst.left.right.ndiv (hw.order.npow Run.snd)).nmod hw.order
  have hc := ((hx.neqNat hy).imp (Run.fst.right.neqNat Run.snd)).and
    ((hs.edge Run.fst.right Run.snd).iff (hw.edge hx hy))
  have hb : Computes X (fun z : A × ℕ => edgeBijection (T z.1) (U z.1) z.2) :=
    (hc.all_lt (ht.order.comp Run.fst.left)).all_lt (ht.order.comp Run.fst)
  exact ((ht.order.neqNat hu.order).and
    (hb.ex_lt (hu.order.npow ht.order))).ext (fun _ => isomorphism_test _ _)

end BoundaryDomains.Effective
