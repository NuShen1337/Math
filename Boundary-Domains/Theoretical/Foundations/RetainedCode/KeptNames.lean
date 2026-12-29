import Theoretical.Foundations.RetainedCode.RankedMask
import Theoretical.Foundations.GameCoding.VertexDecoding
import Theoretical.Foundations.FullWindow.AllowedGraph

/-! # Restoring the original question and answer from a compact index -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Games.kept_iff (H : Games) (e) (u : Fin (H.questions e) × Fin (H.answers e)) :
    H.kept e (number _ _ (some u)).val ↔ u ∈ (H.arena e).vertices := by
  obtain ⟨x,a⟩ := u
  have he := H.test_at e none (some (x,a))
  rw [number_none] at he
  rw [Games.kept,he,and_iff_right (number_positive x a),
    Arena.vertex_iff,Arena.allowed_iff]
  rfl

theorem Games.kept_count (H : Games) (e) :
    (H.arena e).vertices.card = H.before e (H.width e) := by
  rw [Games.before_card]
  refine Finset.card_bij (fun u _ => (number _ _ (some u)).val) ?_ ?_ ?_
  · exact fun u hu => mem_filter.mpr
      ⟨mem_range.mpr (number _ _ (some u)).isLt,(H.kept_iff e _).mpr hu⟩
  · exact fun u _ v _ he => Option.some.inj ((number _ _).injective (Fin.ext he))
  · intro j hj
    obtain ⟨hl,hh⟩ := mem_filter.mp hj
    obtain ⟨u,hu⟩ := (number (H.questions e) (H.answers e)).surjective
      ⟨j,mem_range.mp hl⟩
    have h₁ := congrArg Fin.val hu
    change (number _ _ u).val = j at h₁
    rw [← h₁] at hh
    cases u with
    | none => exact (lt_irrefl 0 hh.1).elim
    | some v => exact ⟨v,(H.kept_iff e v).mp hh,h₁⟩

theorem Games.compact_indices (H : Games) (e) :
    ∃ v : (H.arena e).vertices ≃ Fin (H.before e (H.width e)),
      ∀ u, H.restore e (v u) = (number _ _ (some u.val)).val := by
  let a (u : (H.arena e).vertices) := number _ _ (some u.val)
  have hk (u : (H.arena e).vertices) : H.kept e (a u).val :=
    (H.kept_iff e u.val).mpr u.property
  let v : (H.arena e).vertices → Fin (H.before e (H.width e)) := fun u =>
    ⟨_,before_lt (hk u) (a u).isLt⟩
  have hx (u) : H.restore e (v u) = (a u).val := restore_before (hk u) (a u).isLt
  have hi : Function.Injective v := by
    intro u w hw
    have he := hx u
    rw [hw,hx] at he
    exact Subtype.ext (Option.some.inj ((number _ _).injective (Fin.ext he.symm)))
  have hc : Fintype.card (H.arena e).vertices = Fintype.card (Fin (H.before e (H.width e))) :=
    by rw [Fintype.card_coe,Fintype.card_fin,H.kept_count]
  exact ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hi,hc⟩),hx⟩

end BoundaryDomains.Effective
