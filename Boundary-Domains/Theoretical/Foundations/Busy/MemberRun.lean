import Theoretical.Foundations.EffectiveGraphs.PermutationRead
import Theoretical.Foundations.Busy.BusyInstances

/-! # Recognizing the padded family by finite search -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem eligible_indices {N : ℕ → ℕ} {U : ℕ × ℕ → Graph}
    (hN : Run Zero N) (hU : Run Zero U) :
    Computes Zero (fun p : ℕ × Graph => ∃ e, length e ≤ p.1 ∧ N e ≤ p.1 ∧
      Nonempty (p.2.G ≃g (U (e,p.1)).G)) := by
  let A' := (ℕ × Graph) × ℕ
  have ht : Run Zero (fun q : A' => q.1.2) := Run.fst.right
  have hu : Run Zero (fun q : A' => U (q.2,q.1.1)) :=
    hU.comp (Run.snd.pair Run.fst.left)
  have hi := ht.isomorphic hu
  have hc : Computes Zero (fun q : (ℕ × Graph) × ℕ =>
      N q.2 ≤ q.1.1 ∧ Nonempty (q.1.2.G ≃g (U (q.2,q.1.1)).G)) :=
    ((hN.comp Run.snd).nle Run.fst.left).and hi
  exact (hc.ex_lt ((Run.const 2).npow Run.fst)).ext
    (fun _ => by simp only [length_le])

theorem Uniform.members {F : Samples} (h : Uniform F) :
    Computes Zero (fun p : ℕ × Graph => F.member p.1 p.2) := by
  exact eligible_indices h.size h.padded

end BoundaryDomains.Effective
