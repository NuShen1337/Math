import Theoretical.Foundations.EtrInput.SkipFields
import Theoretical.Foundations.FiniteTestLoops.LoopClosure

/-! # Scanning an arbitrary list of records, then stopping at the end -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

variable {f : V → Bits} {h : A → Bits} {s : A → List V} {skip : Bits → ℕ → ℕ}

theorem present_record (p : Bits) (l : List V) {i : ℕ} (hi : i < l.length) :
    p ++ l.flatMap f =
      prefixBits f p l i ++ (f l[i] ++ (l.drop (i+1)).flatMap f) := by
  have he : p ++ l.flatMap f = prefixBits f p l i ++ (l.drop i).flatMap f := by
    rw [prefixBits,List.append_assoc,← List.flatMap_append,List.take_append_drop]
  rw [he,List.drop_eq_getElem_cons hi,List.flatMap_cons]

theorem locate (hw : ∀ a, (S a).word = h a ++ (s a).flatMap f)
    (hp : ∀ t, 0 < (f t).length)
    (hs : ∀ p t v, skip (p ++ (f t ++ v)) p.length = (p ++ f t).length)
    (hh : Quick S (fun a => (h a).length)) (hi : Quick S i)
    (hk : Quick (extend (extend S)) (fun z => skip (S z.1.1).word z.2)) :
    Quick S (fun a => start f (h a) (s a) (i a)) := by
  have h₀ : Quick S (fun a => start f (h a) (s a) 0) :=
    hh.ext (fun _ => by simp [start,prefixBits])
  have h₁ : Quick (extend (extend S)) (fun z => (S z.1.1).word.length) := Quick.length.up.up
  refine hi.loop (seq := fun a => start f (h a) (s a)) Quick.length h₀
    ((Quick.index.lt h₁).ite hk Quick.index) ?_ ?_
  · intro a j _
    have he : (S a).word = prefixBits f (h a) (s a) j ++ ((s a).drop j).flatMap f := by
      rw [hw,prefixBits,List.append_assoc,← List.flatMap_append,List.take_append_drop]
    rw [he,List.length_append]
    exact Nat.le_add_right _ _
  · intro a j _
    dsimp only
    by_cases hj : j < (s a).length
    · have he := (hw a).trans (present_record (h a) _ hj)
      have hl : start f (h a) (s a) j < (S a).word.length := by
        rw [he,List.length_append,List.length_append]
        exact Nat.lt_add_of_pos_right (Nat.add_pos_left (hp _) _)
      rw [ite_eq_left hl,he,start,hs]
      simp only [start,prefixBits,List.take_succ_eq_append_getElem hj,
        List.flatMap_append,List.flatMap_singleton,List.append_assoc]
    · have hj₀ := Nat.le_of_not_lt hj
      simp [start,prefixBits,List.take_of_length_le hj₀,
        List.take_of_length_le (Nat.le_succ_of_le hj₀),hw]

end BoundaryDomains.EtrInput
