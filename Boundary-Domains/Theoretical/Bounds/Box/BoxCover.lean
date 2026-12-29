import Theoretical.Bounds.Box.BoxBasis
import Theoretical.Bounds.Panel.PortRepeat
import Theoretical.Bounds.Diagram.DiagramLift

/-! # Transporting a full display to a common field order -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

theorem display_repeat [Fintype I] {P : Table (Option I) d} {D : Diagram I R K}
    {T : Table K d} {U : Table R d} (h : Display D F s P T U) (n : ℕ) :
    Display D F (s*n) (fun i => amplify n (P i)) (fun j => amplify n (T j))
      (fun r => amplify n (U r)) := by
  obtain ⟨ha,hb⟩ := amplify_clique h.axes h.full n
  refine ⟨ha,hb,fun i => Compiler.amplified_entries (h.field i) n,fun i => ?_,
    fun j => Payment.amplify_proj (h.proj j) n,
    fun j => Compiler.amplified_entries (h.columns j) n,
    fun j => ?_,fun j => ?_,fun r => axis_repeat n (h.arrows r),
    fun r => Compiler.amplified_entries (h.coeff r) n,fun i j e => ?_,fun r σ j e => ?_⟩
  · rw [amplify_rank n (h.axes.proj i),h.size]
  · rw [amplify_rank n (h.proj j),h.height]
  · rw [← amplify_mul,h.spare,map_zero]
  · rw [← amplify_mul,h.support i j e,map_zero]
  · rw [graph_repeat,← amplify_mul,h.port r σ j e,map_zero]

theorem box_of_axes [Fintype I] {P : Table I d} (ha : Clique P)
    (hd : d = Fintype.card I * s) (hf : ∀ i, Entries F (Z i))
    (hu : ∀ i, (Z i)ᴴ * Z i = 1) (he : ∀ i, plane (Z i) = P i) : Box F Z := by
  refine ⟨hf,fun i j => ?_,hd⟩
  by_cases h : i = j
  · subst j;rw [ite_eq_left rfl,hu]
  · rw [ite_eq_right h]
    exact rectangular_orth (hu i) (hu j) (by rw [he,he];exact ha.orth i j h)

end BoundaryDomains.Bounds.Panels
