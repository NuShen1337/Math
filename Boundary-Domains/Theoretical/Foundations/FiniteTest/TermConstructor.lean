import Theoretical.Foundations.FiniteTest.ReadSyntax

/-! # Executable finite sums, products and squared differences -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {A : Type} [Alphabet A] {n : A → ℕ} {f : A × ℕ → Term} {p q : A → Term}

theorem term_sum (hn : Run Zero n) (hf : Run Zero f) :
    Run Zero (fun a => Term.total (n a) (fun i => f (a,i))) := by
  let step (u : A × ℕ × Term) := Term.plus u.2.2 (f (u.1,u.2.1))
  have hs : Run Zero step :=
    run_plus.comp (Run.snd.right.pair (hf.comp (Run.fst.pair Run.snd.left)))
  exact Run.loop (T := fun a d => Term.total d (fun i => f (a,i))) hn
    (Run.const _) hs (fun _ _ => rfl)

theorem term_prod (hn : Run Zero n) (hf : Run Zero f) :
    Run Zero (fun a => Term.any (n a) (fun i => f (a,i))) := by
  let step (u : A × ℕ × Term) := Term.times u.2.2 (f (u.1,u.2.1))
  have hs : Run Zero step :=
    run_times.comp (Run.snd.right.pair (hf.comp (Run.fst.pair Run.snd.left)))
  exact Run.loop (T := fun a d => Term.any d (fun i => f (a,i))) hn
    (Run.const _) hs (fun _ _ => rfl)

theorem term_neg (hp : Run Zero p) : Run Zero (fun a => (p a).neg) :=
  run_times.comp ((Run.const _).pair hp)

theorem term_sq (hp : Run Zero p) : Run Zero (fun a => (p a).sq) :=
  run_times.comp (hp.pair hp)

theorem term_gap (hp : Run Zero p) (hq : Run Zero q) :
    Run Zero (fun a => (p a).gap (q a)) :=
  term_sq (run_plus.comp (hp.pair (term_neg hq)))

end BoundaryDomains.FiniteTest
