import Theoretical.Foundations.Oracle.FiniteSimulation
import Theoretical.Foundations.Oracle.SearchMachine

/-! # The first jump decides every enumerable predicate -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem no_complement : ¬ Lists Zero (fun e => ¬Halt e) := by
  rintro ⟨r,hr,h⟩
  obtain ⟨c,hc⟩ := search_halt hr
  have hn := (hc 0).trans (h (Nat.pair c 0)).symm
  exact not_iff_self hn.symm

theorem no_decision : ¬Computes Zero Halt := by
  exact fun h => no_complement h.not.lists

theorem Lists.jump_decides (hp : Lists Zero p) : Computes jump p := by
  obtain ⟨r,hr,he⟩ := hp
  have hpre : Lists Zero (fun i : ℕ => p (read i)) :=
    ⟨_,hr.comp ((Run.decode.comp Run.fst).pair Run.snd),fun i => he _⟩
  obtain ⟨c,hc⟩ := list_code hpre
  have hh : Computes jump Halt := Run.oracle
  exact Computes.codes.mp ((hh.comp ((Run.const c).npair Run.id)).ext (fun i => (hc i).symm))

theorem Lists.decided (hp : Lists Zero p) (hx : Run X jump) : Computes X p := by
  exact hp.jump_decides.swap hx

theorem complete_jump : Lists Zero Halt ∧
    (∀ p : ℕ → Prop, Lists Zero p → ManyOne p Halt) ∧ ¬Computes Zero Halt := by
  refine ⟨halting_list,fun p hp => ?_,no_decision⟩
  obtain ⟨c,hc⟩ := list_code hp
  exact ⟨_,(Run.const c).npair Run.id,hc⟩

end BoundaryDomains.Effective
