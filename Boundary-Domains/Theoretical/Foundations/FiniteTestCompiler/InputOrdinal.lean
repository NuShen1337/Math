import Theoretical.Foundations.FiniteTestCompiler.PackedTest

/-! # A gap-free arithmetic enumeration of the input tests -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

theorem ordinal_one (p : Inversion) : Function.Injective (ordinal p) := by
  rintro (⟨i,j⟩|u) (⟨k,l⟩|v) h <;> simp only [ordinal] at h
  · have hu := congrArg (fun t => t / (p.vars+1)) h
    have hv := congrArg (fun t => t % (p.vars+1)) h
    simp only [read_first] at hu
    simp only [read_second] at hv
    rw [option_unique hu,option_unique hv]
  · have := edge_block i j
    omega
  · have := edge_block k l
    omega
  · rw [option_unique (Nat.add_left_cancel h)]

theorem ordinal_system (p : Inversion) :
    ∃ e : TestsOf p ≃ Fin (Fintype.card (TestsOf p)), ∀ i, (e i).val = ordinal p i := by
  let f := fun i => (⟨ordinal p i,ordinal_lt p i⟩ : Fin (Fintype.card (TestsOf p)))
  have hi : Function.Injective f := fun _ _ h => ordinal_one p (congrArg Fin.val h)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,(Fintype.card_fin _).symm⟩
  exact ⟨Equiv.ofBijective f hb,fun _ => rfl⟩

end BoundaryDomains.Bounded
