import Theoretical.Foundations.Oracle.LimitClosure

/-! # The second universal level and coenumerability in the jump -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem PiTwo.complement (hp : PiTwo p) : Lists jump (fun a => ¬p a) := by
  obtain ⟨r,hr,he⟩ := hp
  have ht : Lists Zero (fun v : A × ℕ => ∃ j, r (v.1,v.2,j)) :=
    ⟨_,hr.comp (Run.fst.left.pair (Run.fst.right.pair Run.snd)),fun _ => Iff.rfl⟩
  refine ⟨_,ht.jump_decides.not,fun a => ?_⟩
  simp only [he,not_forall]

theorem piTwo_of_complement (hn : Lists jump (fun a => ¬p a))
    (hq : Computes Zero (fun z : A × A => z.1 = z.2)) : PiTwo p := by
  obtain ⟨r,hr,he⟩ := hn
  have hprod : Computes Zero (fun z : (A × ℕ) × (A × ℕ) => z.1 = z.2) :=
    Computes.pair_eq (hq.comp (Run.fst.left.pair Run.snd.left))
      (Run.fst.right.neqNat Run.snd.right)
  obtain ⟨f,hf,ef⟩ := hr.flag_run.stages hprod
  have hc : Computes Zero (fun z : A × ℕ × ℕ =>
      z.2.1.unpair.2 ≤ z.2.2 ∧ f ((z.1,z.2.1.unpair.1),z.2.2) = 1) :=
    (Run.snd.left.unpair.right.nle Run.snd.right).and
      ((hf.comp ((Run.fst.pair Run.snd.left.unpair.left).pair Run.snd.right)).neqNat (.const 1))
  refine ⟨_,hc,fun a => ⟨?_,?_⟩⟩
  · intro ha i
    obtain ⟨t,ht⟩ := ef (a,i.unpair.1)
    have hnr : ¬r (a,i.unpair.1) := fun h => (he a).mpr ⟨_,h⟩ ha
    refine ⟨max i.unpair.2 t,le_max_left _ _,?_⟩
    simpa [flag,hnr] using ht _ (le_max_right i.unpair.2 t)
  · intro h
    by_contra ha
    obtain ⟨i,hi⟩ := (he a).mp ha
    obtain ⟨t,ht⟩ := ef (a,i)
    obtain ⟨s,hs,hf'⟩ := h (Nat.pair i t)
    simp only [Nat.unpair_pair] at hs hf'
    have hz : f ((a,i),s) = 0 := by simpa [flag,hi] using ht s hs
    exact zero_ne_one (hz.symm.trans hf')

theorem post_two (hq : Computes Zero (fun z : A × A => z.1 = z.2)) :
    PiTwo p ↔ Lists jump (fun a => ¬p a) := by
  exact ⟨PiTwo.complement,fun h => piTwo_of_complement h hq⟩

end BoundaryDomains.Effective
