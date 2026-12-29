import Theoretical.Inverse.Phases.PlaneAction

/-! # Multiplicativity and the central weight in the chosen bases -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem embed_injective (L : Plane K E k) : Function.Injective (embed L) := by
  intro x y h
  exact (basis L).injective (Subtype.ext h)

theorem transport_apply (g : E ≃ₗ[K] E) (L : Plane K E k) (x : Fin k → K) :
    embed (moved g L) (transport g L x) = g (embed L x) := by
  let y : (moved g L).val := g.submoduleMap L.val (basis L x)
  exact congrArg Subtype.val ((basis (moved g L)).apply_symm_apply y)

theorem transport_mul (g h : E ≃ₗ[K] E) (L : Plane K E k) :
    transport (g*h) L = transport g (moved h L) * transport h L := by
  apply LinearEquiv.ext
  intro x
  apply embed_injective (moved (g*h) L)
  rw [transport_apply,moved_mul]
  change _ = embed (moved g (moved h L)) (transport g (moved h L) (transport h L x))
  rw [transport_apply,transport_apply]
  rfl

theorem transport_one (L : Plane K E k) : transport 1 L = 1 := by
  apply LinearEquiv.ext
  intro x
  have he := transport_apply 1 L x
  rw [moved_one] at he
  exact embed_injective L he

theorem transport_scalar (g : E ≃ₗ[K] E) (w : Kˣ) (h : ∀ v, g v = w.val • v)
    (L : Plane K E k) : LinearEquiv.det (transport g L) = w^k := by
  have hs : (transport g L).toLinearMap = w.val • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply embed_injective L
    have he := transport_apply g L x
    rw [moved_fixed g w h,h] at he
    exact he.trans (map_smul (embed L) w.val x).symm
  apply Units.ext
  rw [LinearEquiv.coe_det,hs,LinearMap.det_smul,LinearMap.det_id,Module.finrank_pi,
    Fintype.card_fin,mul_one]
  rfl

end BoundaryDomains.Phase
