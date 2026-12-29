import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # Finite enumeration of all labelled graphs of a given order -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem mask_bound (n m : ℕ) :
    fromBits n (m % 2^(Nat.pair n n)) = fromBits n m := by
  rw [Graph.same]
  refine ⟨rfl,fun i hi j hj => ?_⟩
  change i < n at hi
  change j < n at hj
  have h₁ := lt_trans (Nat.pair_lt_pair_left j hi) (Nat.pair_lt_pair_right n hj)
  have h₂ := lt_trans (Nat.pair_lt_pair_left i hj) (Nat.pair_lt_pair_right n hi)
  simp [edges_of_bits, Nat.testBit_mod_two_pow, h₁, h₂]

theorem Graph.numbered (T : Graph) :
    ∃ m < 2^(Nat.pair T.n T.n), fromBits T.n m = T := by
  obtain ⟨k,h⟩ := Alphabet.onto T
  change fromBits k.unpair.1 k.unpair.2 = T at h
  subst T
  exact ⟨_,Nat.mod_lt _ (by positivity),mask_bound _ _⟩

end BoundaryDomains.Effective
