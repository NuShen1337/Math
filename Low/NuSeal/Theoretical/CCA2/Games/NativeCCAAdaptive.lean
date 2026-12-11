import Theoretical.CCA2.Games.NativeCCASyntax

/-! Adaptive, not merely nonadaptive, decryption-query agreement.
Random tapes and random-function tables can be fixed before interpreting this
finite tree. This is an exact trace theorem, not a computational assumption.
-/
namespace NuSeal.NativeCCA

variable {Seed Tape Core Tag : Type*} [DecidableEq Core] [DecidableEq Tag]

theorem table_result_sound (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (good : GoodCoins enc dec o)
    (seeds : List Seed) (c : Ciphertext Core Tag) (m : Bool)
    (h : tableDecrypt enc o seeds c = some m) : decrypt enc dec o c = some m := by
  unfold tableDecrypt at h
  cases hf : seeds.find? (matchesCipher enc o c) with
  | none => simp [hf] at h
  | some s =>
    have hm := List.find?_some hf
    have hd := matching_seed_decodes enc dec o good c s hm
    simp only [hf, Option.map_some, Option.some.injEq] at h
    simp [decrypt, hd, hm, h]

theorem accepted_known_seed_in_table (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (good : GoodCoins enc dec o)
    (seeds : List Seed) (c : Ciphertext Core Tag) (s : Seed) (m : Bool)
    (hd : dec c.core = some s) (hs : s ∈ seeds)
    (ha : decrypt enc dec o c = some m) : tableDecrypt enc o seeds c = some m := by
  have hm : matchesCipher enc o c s = true := by
    by_contra hn
    simp [decrypt, hd, hn] at ha
  have hex : seeds.find? (matchesCipher enc o c) ≠ none := by
    intro hn
    have hh := (List.find?_eq_none.mp hn) s hs
    exact hh hm
  cases hf : seeds.find? (matchesCipher enc o c) with
  | none => exact (hex hf).elim
  | some t =>
    have ht := List.find?_some hf
    have htd := matching_seed_decodes enc dec o good c t ht
    have hts : t = s := by rw [hd] at htd; exact (Option.some.inj htd).symm
    subst t
    simpa [tableDecrypt, hf, decrypt, hd, hm] using ha

/-- The only possible disagreement on the all-seeds-correct event is a real
acceptance whose decoded seed never appeared in the public query table. -/
theorem table_disagreement_requires_unqueried_acceptance
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (good : GoodCoins enc dec o)
    (seeds : List Seed) (c : Ciphertext Core Tag)
    (hne : decrypt enc dec o c ≠ tableDecrypt enc o seeds c) :
    ∃ s m, dec c.core = some s ∧ decrypt enc dec o c = some m ∧ s ∉ seeds := by
  cases hr : decrypt enc dec o c with
  | none =>
    cases ht : tableDecrypt enc o seeds c with
    | none => exact (hne (hr.trans ht.symm)).elim
    | some m =>
      have hh := table_result_sound enc dec o good seeds c m ht
      simp [hr] at hh
  | some m =>
    obtain ⟨s, hd, _⟩ := accepted_reencrypts enc dec o c m hr
    refine ⟨s, m, hd, rfl, ?_⟩
    intro hs
    exact hne (hr.trans (accepted_known_seed_in_table enc dec o good seeds c s m hd hs hr).symm)

inductive DecryptionTree (C Result : Type*) where
  | done : Result → DecryptionTree C Result
  | query : C → (Option Bool → DecryptionTree C Result) → DecryptionTree C Result

namespace DecryptionTree
variable {C Result : Type*}

def run (oracle : C → Option Bool) : DecryptionTree C Result → Result
  | .done r => r
  | .query c next => run oracle (next (oracle c))

/-- Queries are collected along the simulator's adaptive path. -/
def avoids (sim : C → Option Bool) (bad : C → Prop) : DecryptionTree C Result → Prop
  | .done _ => True
  | .query c next => ¬ bad c ∧ avoids sim bad (next (sim c))

theorem run_eq_of_avoids (real sim : C → Option Bool) (bad : C → Prop)
    (agree : ∀ c, ¬ bad c → real c = sim c) (tree : DecryptionTree C Result)
    (safe : avoids sim bad tree) : run real tree = run sim tree := by
  induction tree with
  | done r => rfl
  | query c next ih =>
    obtain ⟨hc, hn⟩ := safe
    simp only [run, agree c hc]
    exact ih (sim c) hn

/-- Both stages retain the first-stage result. The second-stage query tree
may depend on it and on the challenge, as required for adaptive CCA2. -/
theorem two_stage_agreement {State : Type*}
    (real0 sim0 real1 sim1 : C → Option Bool) (bad0 bad1 : C → Prop)
    (agree0 : ∀ c, ¬ bad0 c → real0 c = sim0 c)
    (agree1 : ∀ c, ¬ bad1 c → real1 c = sim1 c)
    (first : DecryptionTree C State) (second : State → DecryptionTree C Result)
    (safe0 : avoids sim0 bad0 first)
    (safe1 : avoids sim1 bad1 (second (run sim0 first))) :
    run real1 (second (run real0 first)) = run sim1 (second (run sim0 first)) := by
  rw [run_eq_of_avoids real0 sim0 bad0 agree0 first safe0]
  exact run_eq_of_avoids real1 sim1 bad1 agree1 _ safe1

end DecryptionTree
end NuSeal.NativeCCA
