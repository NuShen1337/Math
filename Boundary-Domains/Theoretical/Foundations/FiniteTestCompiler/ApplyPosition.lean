import Theoretical.Foundations.FiniteTestCompiler.ReadTest
import Theoretical.Foundations.FiniteTestCompiler.WireValues

/-! # The wrapped block number for a general input position -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

theorem quick_tests : Quick inversionInput (fun p => Fintype.card (TestsOf p)) :=
  ((input_vars.succ.mul input_vars.succ).add input_count.succ).ext
    (fun p => (tests_size p).symm)

theorem quick_signal (hp : Pull inversionInput S p) (hx : Quick S x) (a : Port) :
    Quick S (fun i => valueAt (p i) (x i) a) := by
  let hn := input_vars.comp hp
  let b := hn.succ.mul hn.succ
  exact (hx.lt b).ite (paired_signal hn hx a) ((hx.eq b).ite (idle_signal hn a)
    ((read_fields hp ((hx.sub b).sub (.const 1))).clause hn a))

end BoundaryDomains.Bounded
