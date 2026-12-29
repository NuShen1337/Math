import Theoretical.Foundations.Oracle.LimitPair
import Theoretical.Foundations.Oracle.CountedSteps

/-! # Stabilization through primitive recursion -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Stages.recursion {u v : ℕ → Part ℕ} (hu : Stages u) (hv : Stages v) :
    Stages (fun p : ℕ =>
      let (a,n) := p.unpair
      Nat.rec (u a) (fun j r => r >>= fun y => v (Nat.pair a (Nat.pair j y))) n) := by
  obtain ⟨f,hf,ef⟩ := hu
  obtain ⟨g,hg,eg⟩ := hv
  let F (x : ℕ × ℕ) (n : ℕ) : ℕ := Nat.rec (f x)
    (fun j r => g (Nat.pair x.1 (Nat.pair j r), x.2)) n
  have hF : Run Zero (fun p : (ℕ × ℕ) × ℕ => F p.1 p.2) := by
    apply Run.steps (T:=F) (step:=fun z => g (Nat.pair z.1.1
        (Nat.pair z.2.1 z.2.2),z.1.2)) hf
    · exact hg.comp ((Run.fst.left.npair (Run.snd.left.npair Run.snd.right)).pair Run.fst.right)
    · exact fun _ _ => rfl
  have haux : Run Zero (fun z : ℕ × ℕ => F (z.1.unpair.1,z.2) z.1.unpair.2) :=
    hF.comp ((Run.fst.unpair.left.pair Run.snd).pair Run.fst.unpair.right)
  refine ⟨_,haux,fun i y hy => ?_⟩
  dsimp only [Part.bind_eq_bind] at hy
  change ∃ t, ∀ s ≥ t, F (i.unpair.1,s) i.unpair.2 = y
  revert y
  induction i.unpair.2 with
  | zero => exact ef _
  | succ m ih =>
    intro y hy
    obtain ⟨b,hb,hy⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨s,hs⟩ := ih b hb
    obtain ⟨t,ht⟩ := eg _ y hy
    refine ⟨max s t,fun k hk => ?_⟩
    change g (Nat.pair i.unpair.1 (Nat.pair m (F (i.unpair.1,k) m)),k) = y
    rw [hs k (le_of_max_le_left hk)]
    exact ht k (le_of_max_le_right hk)

end BoundaryDomains.Effective
