import Theoretical.Foundations.FiniteTestLoops.LoopShift

/-! # Substitution of computed parameters -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Pull.realizes (hf : Pull S T f) (c : Code) :
    Quick T (fun b => c.eval (S (f b))) := by
  induction c generalizing A B S T f with
  | literal n => exact Quick.const _
  | length => exact Quick.length.ext (fun b => congrArg List.length (hf.1 b).symm)
  | slot j => exact hf.2 j
  | read i hi =>
    refine (hi hf).read.ext (fun b => ?_)
    rw [Code.eval,Tape.atBit,Tape.atBit,hf.1]
  | gate o a b ha hb => exact Quick.gate o (ha hf) (hb hf)
  | total n p hn hp => exact (hn hf).sum (hp hf.lift)
  | carry n m z p hn hm hz hp => exact (hn hf).iter (hm hf) (hz hf) (hp hf.lift.lift)

theorem Quick.comp (hx : Quick S x) (hf : Pull S T f) : Quick T (fun b => x (f b)) := by
  obtain ⟨c,hc⟩ := hx
  exact (hf.realizes c).ext fun b => hc _

theorem Pull.id : Pull S S id :=
  ⟨fun _ => rfl,Quick.slot⟩

theorem Pull.comp (hf : Pull S T f) (hg : Pull T U g) : Pull S U (fun c => f (g c)) :=
  ⟨fun c => (hf.1 _).trans (hg.1 c),fun i => (hf.2 i).comp hg⟩

theorem Pull.pair {j : B → ℕ} (hf : Pull S T f) (hj : Quick T j) :
    Pull (extend S) T (fun b => (f b,j b)) := by
  refine ⟨hf.1,fun i => ?_⟩
  cases i with
  | zero => exact hj
  | succ i => exact (hf.2 i).ext (fun b => (Tape.push_tail _ _ i).symm)

theorem Quick.subst {h : A × ℕ → ℕ} (hh : Quick (extend S) h) (hx : Quick S x) :
    Quick S (fun a => h (a,x a)) :=
  hh.comp (Pull.id.pair hx)

end BoundaryDomains.Bounded
