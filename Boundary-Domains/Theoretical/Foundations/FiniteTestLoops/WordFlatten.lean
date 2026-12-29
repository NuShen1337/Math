import Theoretical.Foundations.FiniteTestLoops.WordIndex

/-! # The bounded flat-map instruction and its index arithmetic -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {h : A × ℕ → List Bool}

theorem Emit.block_length (hh : Emit (extend S) h) (hn : Quick S n) :
    Quick S (fun a => (blocks (n a) (fun i => h (a,i))).length) :=
  (hn.sum hh.1).ext (fun _ => (block_size _ _).symm)

theorem Emit.blocks (hn : Quick S n) (hh : Emit (extend S) h) :
    Emit S (fun a => Bounded.blocks (n a) (fun i => h (a,i))) := by
  have hu : Pull (extend S) (extend (extend S)) (fun x => (x.1.1,x.2)) :=
    Pull.up.lift
  have hv := hh.comp hu
  have hl := (Emit.block_length hv Quick.index).comp hu
  have hj : Quick (extend (extend S)) (fun x => x.1.2) := Quick.index.up
  refine ⟨hh.block_length hn,?_⟩
  apply (hn.up.ex_lt ((hl.le hj).and (hv.atIndex (hj.sub hl)))).ext
  intro a
  exact (block_hit (n a.1) a.2 (fun i => h (a.1,i))).symm

end BoundaryDomains.Bounded
