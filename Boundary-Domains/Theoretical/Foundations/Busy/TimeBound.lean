import Theoretical.Foundations.Busy.BinarySize
import Theoretical.Foundations.Busy.HaltTime

/-! # Search, output costs and Busy Beaver -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem BB_run : Run jump BB := by
  exact (Run.const 1).nmax ((elapsed_run.comp Run.snd).sup
    ((Run.const 2).npow Run.id))

theorem search_time {r : ℕ × ℕ → Prop} (hr : Computes Zero r) :
    ∃ c : ℕ, ∀ i, (∃ t, r (Nat.pair c i,t)) →
      ∃ t < elapsed (Nat.pair c i), r (Nat.pair c i,t) := by
  obtain ⟨c,hc⟩ := search_program hr
  refine ⟨c,fun i h => ?_⟩
  have hh := (hc i _).mpr ⟨Nat.find_spec h,fun _ h' => Nat.find_min h h'⟩
  exact ⟨_,output_lt_elapsed hh,Nat.find_spec h⟩

theorem compute_time {f : ℕ → ℕ} (hf : Run Zero f) :
    ∃ c : ℕ, ∀ i, f i < elapsed (Nat.pair c i) := by
  obtain ⟨c,hc⟩ := search_time ((hf.comp Run.fst.unpair.right).neqNat Run.snd)
  refine ⟨c,fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := hc i ⟨f i,by simp⟩
  simpa only [Nat.unpair_pair] using (lt_of_eq_of_lt e ht)

theorem BB_dominates {f : ℕ → ℕ} (hf : Run Zero f) :
    ∃ n, ∀ k ≥ n, f k < BB k := by
  obtain ⟨c,hc⟩ := compute_time hf
  exact ⟨max 6 (c+1),fun k hk => lt_of_lt_of_le (hc k)
    (elapsed_le_BB (short_constant c k hk))⟩

end BoundaryDomains.Effective
