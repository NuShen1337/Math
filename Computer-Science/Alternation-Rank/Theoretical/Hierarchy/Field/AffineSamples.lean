import Theoretical.Witness.WitnessProbability
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace NPOracle

namespace AffineSamples

variable {F I : Type} [Field F]

/-- A nonzero parameter makes a point on a uniformly sampled affine line
uniform, independently of the line's fixed input. -/
def linePoint (x : I → F) (t : F) (ht : t ≠ 0) : (I → F) ≃ (I → F) where
  toFun v i := x i + t * v i
  invFun u i := (u i - x i) / t
  left_inv v := by
    funext i
    change (x i + t * v i - x i) / t = v i
    field_simp
    ring
  right_inv u := by
    funext i
    change x i + t * ((u i - x i) / t) = u i
    field_simp
    ring

theorem line_sample_count [Fintype F] [Fintype I] [DecidableEq I] (x : I → F) (t : F) (ht : t ≠ 0)
    (event : (I → F) → Prop) :
    eventCount (I → F) (fun v => event (fun i => x i + t * v i)) =
      eventCount (I → F) event := by
  let e := linePoint x t ht
  have h :
      {v : I → F // event (fun i => x i + t * v i)} ≃ {u : I → F // event u} :=
    { toFun := fun v => ⟨e v.val, v.property⟩
      invFun := fun u => ⟨e.symm u.val, by
        change event (e (e.symm u.val))
        rw [e.apply_symm_apply]
        exact u.property⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.val) }
  rw [eventCount_card, eventCount_card, Nat.card_congr h]

/-- Independent affine slope and intercept give jointly uniform values at
any two distinct field inputs. -/
def pairEvaluation (x y : F) (hxy : x ≠ y) : (F × F) ≃ (F × F) where
  toFun p := (p.1 * x + p.2, p.1 * y + p.2)
  invFun p :=
    let slope := (p.1 - p.2) / (x - y)
    (slope, p.1 - slope * x)
  left_inv p := by
    have h : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hs : (p.1 * x + p.2 - (p.1 * y + p.2)) / (x - y) = p.1 := by
      field_simp
      ring
    apply Prod.ext hs
    change p.1 * x + p.2 - ((p.1 * x + p.2 - (p.1 * y + p.2)) / (x - y)) * x = p.2
    rw [hs]
    ring
  right_inv p := by
    have h : x - y ≠ 0 := sub_ne_zero.mpr hxy
    apply Prod.ext
    · change ((p.1 - p.2) / (x - y)) * x + (p.1 - ((p.1 - p.2) / (x - y)) * x) = p.1
      ring
    · change ((p.1 - p.2) / (x - y)) * y + (p.1 - ((p.1 - p.2) / (x - y)) * x) = p.2
      field_simp
      ring

theorem affine_pair_fiber [Fintype F] (x y u v : F) (hxy : x ≠ y) :
    eventCount (F × F) (fun p => p.1 * x + p.2 = u ∧ p.1 * y + p.2 = v) = 1 := by
  classical
  let e := pairEvaluation x y hxy
  have he : (fun p : F × F => p.1 * x + p.2 = u ∧ p.1 * y + p.2 = v) =
      (fun p => p = e.symm (u, v)) := by
    funext p
    apply propext
    constructor
    · intro hp
      exact e.injective ((Prod.ext hp.1 hp.2).trans (e.apply_symm_apply _).symm)
    · rintro rfl
      exact ⟨congrArg Prod.fst (e.apply_symm_apply (u, v)),
        congrArg Prod.snd (e.apply_symm_apply (u, v))⟩
  rw [he, eventCount_card, Nat.card_eq_fintype_card, Fintype.card_subtype_eq]

end AffineSamples

end NPOracle
