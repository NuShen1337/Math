import Theoretical.Hierarchy.Advice.LautemannModel
import Theoretical.Witness.AdaptiveCoupling
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Pi

namespace NPOracle

variable {G : Type} [Group G] [Fintype G] (A : Finset G)

private theorem miss_fiber (t : Nat) (g : G) :
    eventCount (Fin t → G) (fun shifts => ∀ j, g * shifts j ∉ A) =
      (Fintype.card G - A.card) ^ t := by
  classical
  let equiv : {s : Fin t → G // ∀ j, g * s j ∉ A} ≃ (Fin t → {x : G // x ∉ A}) :=
    { toFun := fun s j => ⟨g * s.val j, s.property j⟩
      invFun := fun s => ⟨fun j => g⁻¹ * (s j).val, fun j => by simpa using (s j).property⟩
      left_inv := fun s => Subtype.ext (funext (fun j => by simp))
      right_inv := fun s => funext fun j => Subtype.ext (by simp) }
  have hA : Fintype.card {x : G // x ∈ A} = A.card := Fintype.card_coe A
  rw [eventCount_card, Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl, hA]

/-- Finite translate cover used for the YES case of Sipser–Gács–Lautemann. -/
theorem loud_acceptance_has_cover (t : Nat)
    (h : Fintype.card G * (Fintype.card G - A.card) ^ t < Fintype.card G ^ t) :
    CoversByShifts A t := by
  classical
  unfold CoversByShifts
  by_contra! hn
  let bad (shifts : Fin t → G) (g : G) := ∀ j, g * shifts j ∉ A
  let all := (Finset.univ : Finset G).toList
  have he : eventCount (Fin t → G) (fun s => ∃ g ∈ all, bad s g) =
      Fintype.card (Fin t → G) := by
    have he : (fun s => ∃ g ∈ all, bad s g) = (fun _ => True) := by
      funext s
      obtain ⟨g, hg⟩ := hn s
      exact propext (iff_true_intro ⟨g, by simp [all], hg⟩)
    rw [he]
    simp [eventCount]
  -- Use the unscaled union bound, charging the size of each bad fiber.
  have hcard : eventCount (Fin t → G) (fun s => ∃ g ∈ all, bad s g) ≤
      all.length * (Fintype.card G - A.card) ^ t := by
    let c := Fintype.card (Fin t → G)
    have hc : 0 < c := Fintype.card_pos
    have hc' := weighted_list_union all bad c
      (fun _ => (Fintype.card G - A.card) ^ t) (fun g _ => by rw [miss_fiber, Nat.mul_comm])
    have hsum : (all.map (fun _ => (Fintype.card G - A.card) ^ t)).sum =
        all.length * (Fintype.card G - A.card) ^ t := by simp [List.map_const', List.sum_replicate]
    rw [hsum, Nat.mul_comm _ c] at hc'
    exact Nat.le_of_mul_le_mul_left hc' hc
  rw [he, Fintype.card_fun, Fintype.card_fin] at hcard
  have hg : all.length = Fintype.card G := by simp [all]
  exact h.not_ge (hg ▸ hcard)

private theorem accepted_fiber (s : G) :
    eventCount G (fun g => g * s ∈ A) = A.card := by
  classical
  let e : {g : G // g * s ∈ A} ≃ A :=
    { toFun := fun g => ⟨g.val * s, g.property⟩
      invFun := fun x => ⟨x.val * s⁻¹, by simp [mul_assoc]⟩
      left_inv := fun g => Subtype.ext (by simp [mul_assoc])
      right_inv := fun x => Subtype.ext (by simp [mul_assoc]) }
  rw [eventCount_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A cover by t translates cannot exist for the small acceptance sets
in the NO case. -/
theorem small_acceptance_has_no_cover (t : Nat) (h : t * A.card < Fintype.card G) :
    ¬ CoversByShifts A t := by
  classical
  rintro ⟨s, hs⟩
  let indices := List.finRange t
  let hit (g : G) (j : Fin t) := g * s j ∈ A
  have he : eventCount G (fun g => ∃ j ∈ indices, hit g j) = Fintype.card G := by
    have he : (fun g => ∃ j ∈ indices, hit g j) = (fun _ => True) := by
      funext g
      obtain ⟨j, hj⟩ := hs g
      exact propext (iff_true_intro ⟨j, List.mem_finRange j, hj⟩)
    rw [he]
    simp [eventCount]
  let _ : Nonempty G := ⟨1⟩
  have hc : 0 < Fintype.card G := Fintype.card_pos
  have hu := weighted_list_union indices hit (Fintype.card G) (fun _ => A.card)
    (fun j _ => by rw [accepted_fiber, Nat.mul_comm])
  have hsum : (indices.map (fun _ => A.card)).sum = t * A.card := by
    simp [indices, List.map_const', List.sum_replicate]
  rw [he, hsum, Nat.mul_comm (t * A.card)] at hu
  exact h.not_ge (Nat.le_of_mul_le_mul_left hu hc)

/-- The finite shift-cover predicate, with the rejection and acceptance
conditions stated directly as integral tape counts. -/
theorem lautemann_shift_gap (t : Nat)
    (promise : t * A.card < Fintype.card G ∨
      Fintype.card G * (Fintype.card G - A.card) ^ t < Fintype.card G ^ t) :
    CoversByShifts A t ↔ Fintype.card G ≤ t * A.card := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun hn => small_acceptance_has_no_cover A t hn h)
  · intro h
    rcases promise with hn | hy
    · exact (hn.not_ge h).elim
    · exact loud_acceptance_has_cover A t hy

end NPOracle
