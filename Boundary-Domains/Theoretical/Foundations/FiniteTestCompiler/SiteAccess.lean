import Theoretical.Foundations.FiniteTestCompiler.ReadLink
import Theoretical.Foundations.FiniteTestPrinting.BlockTest

/-! # A test for equality of primary or private registers -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

variable {U : Type}
  {C : BlockInput Inversion (fun p => Registers (Fin p.vars) (Fin p.count) U)
    TestsOf (Port ⊕ U)}

theorem wire_access (he : ∀ p i, (C.index p i).val = ordinal p i)
    (hp : Pull inversionInput S p) (hx : Quick S x) (hy : Quick S y)
    (a b : Port ⊕ U) : Test S (fun i =>
      (attach (p i).clause (C.read (p i) (x i)) a : Registers _ _ U) =
        attach (p i).clause (C.read (p i) (y i)) b) := by
  rcases a with a|a <;> rcases b with b|b <;>
    simp only [attach,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq]
  · exact ((access_read he hp hx a).eq (access_read he hp hy b)).ext
      (fun _ => signal_unique.eq_iff)
  · exact (Test.bool false).ext (fun _ => by simp)
  · exact (Test.bool false).ext (fun _ => by simp)
  · refine Test.and ?_ (Known.const a b)
    let hn := quick_tests.comp hp
    apply ((hx.mod hn).eq (hy.mod hn)).ext
    intro i
    rw [BlockInput.read,BlockInput.read,Equiv.apply_eq_iff_eq,Fin.ext_iff]

end BoundaryDomains.Bounded
