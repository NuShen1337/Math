import Theoretical.Foundations.Oracle.OracleLoop
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Bounded conjunction of relatively enumerable tests -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u : A → ℕ} {r : A × ℕ → Prop}

theorem bounded_stages {R : ℕ → ℕ → Prop} {n : ℕ} (h : ∀ i < n, ∃ j, R i j) :
    ∃ k, ∀ i < n, ∃ j ≤ k, R i j := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨j,hj⟩ := h n (by omega)
    refine ⟨max k j,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · obtain ⟨l,hl,el⟩ := hk i h'
      exact ⟨l,le_trans hl (le_max_left _ _),el⟩
    · exact ⟨j,le_max_right _ _,hj⟩

theorem Lists.all_lt (hr : Lists X r) (hu : Run X u) :
    Lists X (fun a => ∀ i < u a, r (a,i)) := by
  obtain ⟨s,hs,e⟩ := hr
  have h : Computes X (fun z : ((A × ℕ) × ℕ) × ℕ => s ((z.1.1.1,z.1.2), z.2)) :=
    hs.comp ((Run.fst.left.left.pair Run.fst.right).pair Run.snd)
  refine ⟨_,(h.ex_le Run.fst.right).all_lt (hu.comp Run.fst),fun a => ?_⟩
  constructor
  · intro ha
    exact bounded_stages (R:=fun i j => s ((a,i),j)) (fun i hi => (e _).mp (ha i hi))
  · rintro ⟨k,hk⟩ i hi
    obtain ⟨j,_,hj⟩ := hk i hi
    exact (e _).mpr ⟨j,hj⟩

theorem Lists.ex_lt (hr : Lists X r) (hu : Run X u) :
    Lists X (fun a => ∃ i < u a, r (a,i)) := by
  exact ((Run.snd.nlt (hu.comp Run.fst)).lists.and hr).exists_code

theorem Lists.all_le (hr : Lists X r) (hu : Run X u) :
    Lists X (fun a => ∀ i ≤ u a, r (a,i)) := by
  exact (hr.all_lt hu.succ).ext (fun _ => by simp only [Nat.lt_succ_iff])

theorem Lists.ex_le (hr : Lists X r) (hu : Run X u) :
    Lists X (fun a => ∃ i ≤ u a, r (a,i)) := by
  exact (hr.ex_lt hu.succ).ext (fun _ => by simp only [Nat.lt_succ_iff])

theorem Computes.number (he : Computes X (fun p : A × A => p.1 = p.2)) :
    ∃ f : A → ℕ, Run X f ∧ ∀ a, read (f a) = a := by
  have h : Computes X (fun p : A × ℕ => read p.2 = p.1) :=
    he.comp ((Run.decode.comp Run.snd).pair Run.fst)
  exact h.select Alphabet.onto

end BoundaryDomains.Effective
