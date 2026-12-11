module

public import Statement
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Paper

open NuSeal
open scoped BigOperators

theorem _root_.Solution.scalar_cancellation : ScalarCancellation := by
  intro q n m A x e r payload e₀
  have transpose :
      (∑ i, (∑ j, A i j * x j) * r i) = ∑ j, x j * (∑ i, A i j * r i) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm]
  rw [transpose]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem _root_.Solution.authenticated_roundtrip : AuthenticatedRoundtrip := by
  intro b τ Core _ enc dec j h tag s m good
  simp [openPacket, sealPacket, good, BitVec.xor_assoc]

theorem _root_.Solution.fresh_challenge_query : FreshChallengeQuery := by
  intro b τ Core _ enc dec j h tag s m p different decoded accepted
  have ok : p.core = enc s ∧ p.confirmation = j s ∧ p.auth = tag s p.masked := by
    by_contra hn
    simp [openPacket, decoded, hn] at accepted
  refine ⟨?_, ok.2.2⟩
  intro same
  apply different
  cases p with
  | mk c a y z =>
    simp only [sealPacket] at same ⊢
    rcases ok with ⟨hc, ha, hz⟩
    dsimp at hc ha hz
    simp only [Packet.mk.injEq]
    exact ⟨hc, ha, same, hz.trans (congrArg (tag s) same)⟩

theorem _root_.Solution.cached_seed_unique : CachedSeedUnique := by
  intro Seed Core enc dec s t hs ht same
  exact Option.some.inj (hs.symm.trans ((congrArg dec same).trans ht))

end Paper
