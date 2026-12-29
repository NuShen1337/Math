import Statement.Bounds.LocalMaps.MapData
import Theoretical.Bounds.Binary.CellMass

/-! # Accounting for the observations available at one endpoint -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

theorem weights_positive (hW : ∀ e x, 0 < W e x) (l r : E → V) (v : V) (x : Word A) :
    0 < weightsAt l r W v x := by
  unfold weightsAt
  split
  · rename_i h
    exact sum_pos (fun e _ => hW e x) h
  exact one_pos

theorem incident_mem (e : E) (h : ∀ e, j e = l e ∨ j e = r e) : e ∈ incidence l r (j e) := by
  exact mem_filter.mpr ⟨mem_univ _,(h e).imp Eq.symm Eq.symm⟩

theorem incident_lower (hW : ∀ e x, 0 < W e x) (e : E) (h : ∀ e, j e = l e ∨ j e = r e)
    (x : Word A) : W e x ≤ weightsAt l r W (j e) x := by
  have hmem := incident_mem e h
  rw [weightsAt,ite_eq_left (show (incidence l r (j e)).Nonempty from ⟨e,hmem⟩)]
  exact single_le_sum (f:=fun i => W i x) (fun i _ => (hW i x).le) hmem

theorem loads_at_word (hW : ∀ e x, 0 < W e x) (hn : ∀ x, ∑ e, W e x = 1)
    (hj : ∀ e, j e = l e ∨ j e = r e)
    (hd : ∀ v, (univ.filter fun e => j e = v).card ≤ Δ) (x : Word A) :
    (∑ e, weightsAt l r W (j e) x) ≤ 2*(Δ:ℝ) := by
  let f (e a : E) := if j e = l a ∨ j e = r a then W a x else 0
  have ha (e : E) : weightsAt l r W (j e) x = ∑ a, f e a := by
    rw [weightsAt,ite_eq_left (show (incidence l r (j e)).Nonempty from ⟨e,incident_mem e hj⟩)]
    simp only [f,incidence,sum_filter,eq_comm (a:=j e)]
  have hb (a : E) : (∑ e, f e a) ≤ 2*(Δ:ℝ)*W a x := by
    let D := fun v => univ.filter fun e => j e = v
    have hcard : (D (l a) ∪ D (r a)).card ≤ 2*Δ :=
      (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (hd _) (hd _))
    have he : (univ.filter fun e => j e = l a ∨ j e = r a) = D (l a) ∪ D (r a) := by
      ext e
      simp [D]
    unfold f
    rw [← sum_filter,he,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hW a x).le
  simp only [ha]
  rw [Finset.sum_comm]
  refine (sum_le_sum (fun a _ => hb a)).trans ?_
  rw [← Finset.mul_sum,hn,mul_one]

variable [Fintype A]

theorem mass_sum (hn : ∀ x, ∑ e, W e x = 1) :
    (∑ e, mass (W e)) = Fintype.card (Word A) := by
  unfold mass
  rw [Finset.sum_comm]
  simp [hn]

end BoundaryDomains.Bounds.Local
