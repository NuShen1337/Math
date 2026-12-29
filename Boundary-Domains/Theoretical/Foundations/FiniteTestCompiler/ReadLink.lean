import Theoretical.Foundations.FiniteTestCompiler.ApplyPosition

/-! # The uniform arithmetic lookup realizes the block enumeration -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

variable {I : Inversion → Type}
  {C : BlockInput Inversion I TestsOf B}

theorem read_ordinal (he : ∀ p i, (C.index p i).val = ordinal p i)
    (p : Inversion) (x : ℕ) :
    ordinal p (C.read p x) = x % Fintype.card (TestsOf p) := by
  rw [← he,BlockInput.read,Equiv.apply_symm_apply]

theorem access_read (he : ∀ p i, (C.index p i).val = ordinal p i)
    (hp : Pull inversionInput S p) (hx : Quick S x) (a : Port) :
    Quick S (fun i =>
      signalNumber (plug (p i).clause (C.read (p i) (x i)) a)) := by
  apply (quick_signal hp (hx.mod (quick_tests.comp hp)) a).ext
  intro i
  rw [← read_ordinal he,signal_at]

end BoundaryDomains.Bounded
