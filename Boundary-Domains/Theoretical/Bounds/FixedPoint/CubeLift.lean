import Theoretical.Bounds.FixedPoint.GridLimit

/-! # Encoding all cube coordinates and a single slack coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}
open Filter Topology
variable [Fintype I] {n : ℕ}

theorem complete_mass (p : I → ℝ) (hp : ∀ i, |p i| ≤ 1) :
    (∀ i, 0 ≤ (p i+1)/(2*(Fintype.card I+1:ℝ))) ∧
    (∑ i, (p i+1)/(2*(Fintype.card I+1:ℝ))) ≤ 1 := by
  constructor
  · intro i
    exact div_nonneg (by linarith [(abs_le.mp (hp i)).1]) (by positivity)
  rw [← Finset.sum_div,div_le_iff₀ (by positivity)]
  have he := sum_le_sum (s:=univ) (fun i _ => show p i+1 ≤ 2 by linarith [(abs_le.mp (hp i)).2])
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  linarith

theorem cube_point (f : (I → ℝ) → I → ℝ) (hf : Continuous f)
    (hb : ∀ x i, |f x i| ≤ 1) : ∃ x, f x = x := by
  let d : ℝ := 2*(Fintype.card I+1:ℝ)
  have hd : d ≠ 0 := by unfold d; positivity
  let decode := fun (x : Option I → ℝ) i => x (some i)*d-1
  let p := fun x i => (f (decode x) i+1)/d
  let F := fun x => fun j : Option I => j.elim (1-∑ i, p x i) (p x)
  have hc : Continuous decode := by unfold decode; fun_prop
  have hc' (i : I) : Continuous fun x => p x i :=
    (((continuous_apply i).comp (hf.comp hc)).add continuous_const).div_const _
  have hF : Continuous F := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact continuous_const.sub (continuous_finsetSum _ (fun j _ => hc' j))
    | some i => exact hc' i
  have hn (x : Option I → ℝ) (i : Option I) : 0 ≤ F x i := by
    obtain ⟨hp,hs⟩ := complete_mass _ (hb (decode x))
    cases i with
    | none => exact sub_nonneg.mpr hs
    | some i => exact hp i
  have hs (x : Option I → ℝ) : ∑ i, F x i = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel 1 _
  obtain ⟨x,hx⟩ := simplex_point F hF hn hs
  refine ⟨decode x,funext fun i => ?_⟩
  have he : (f (decode x) i+1)/d = x (some i) := congrFun hx (some i)
  change _ = x (some i)*d-1
  rw [← he,div_mul_cancel₀ _ hd,add_sub_cancel_right]

end BoundaryDomains.Bounds.Preference
