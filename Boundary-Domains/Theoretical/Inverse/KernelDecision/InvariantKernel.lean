import Statement.Inverse.FreeFrame.OrbitData

/-! # Invariance under every right multiplier of the generated left ideal -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Short Orbit
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem span_kills (F : I → Module.End ℂ E) (x : E) (hx : ∀ i, F i x = 0)
    {T : Module.End ℂ E} (h : T ∈ Submodule.span (Module.End ℂ E) (Set.range F)) :
    T x = 0 := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact hx i
  | zero => rfl
  | add u v _ _ hu hv => simp [hu,hv]
  | smul a v _ hv =>
    change a (v x) = 0
    rw [hv,map_zero]

theorem reducing_kernel (F : I → Module.End ℂ E) (A B : Module.End ℂ E)
    (h : ∀ i, F i * A ∈ Submodule.span (Module.End ℂ E) (Set.range F) ∧
      F i * B ∈ Submodule.span (Module.End ℂ E) (Set.range F))
    (x : E) (hx : ∀ i, F i x = 0) : ∀ i, F i (A x) = 0 ∧ F i (B x) = 0 :=
  fun i => ⟨span_kills F x hx (h i).1,span_kills F x hx (h i).2⟩

theorem image_span {S : Type} [Ring S] (ρ : S →+* Module.End ℂ E) (F : I → S)
    {T : S} (h : T ∈ Submodule.span S (Set.range F)) :
    ρ T ∈ Submodule.span (Module.End ℂ E) (Set.range (ρ ∘ F)) := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul a b _ hb =>
    rw [smul_eq_mul,map_mul]
    exact Submodule.smul_mem _ (ρ a) hb

theorem two_sided_kernel {S : Type} [Ring S] (ρ : S →+* Module.End ℂ E) (F : I → S)
    (h : ∀ f ∈ Submodule.span S (Set.range F), ∀ g : S,
      f*g ∈ Submodule.span S (Set.range F))
    (A B : S) (x : E) (hx : ∀ i, ρ (F i) x = 0) :
    ∀ i, ρ (F i) (ρ A x) = 0 ∧ ρ (F i) (ρ B x) = 0 := by
  have he (i : I) (g : S) : ρ (F i)*ρ g ∈
      Submodule.span (Module.End ℂ E) (Set.range (ρ ∘ F)) := by
    rw [← map_mul]
    exact image_span ρ F (h _ (Submodule.subset_span (Set.mem_range_self i)) g)
  exact reducing_kernel (ρ ∘ F) (ρ A) (ρ B) (fun i => ⟨he i A,he i B⟩) x hx

end BoundaryDomains.KernelDecision
