import Theoretical.CCA2.Games.NativeCCAAdaptive
import Theoretical.CCA2.Sampling.NativeCCALazyOracle

/-! The CCA table simulation requires correctness only on cached seeds.
This removes the logical use of correctness on exponentially many untouched
seeds. It does not by itself prove the entire ROM challenge coupling.
-/
namespace NuSeal.NativeCCA.LocalTable

variable {Seed Tape Core Tag : Type*} [DecidableEq Core] [DecidableEq Tag]

def GoodOn (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed) : Prop :=
  ∀ seed ∈ seeds, dec (enc seed (o.coins seed)) = some seed

theorem matching_known_seed_decodes
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed) (good : GoodOn enc dec o seeds)
    (c : Ciphertext Core Tag) (s : Seed) (hs : s ∈ seeds)
    (hm : matchesCipher enc o c s = true) : dec c.core = some s := by
  have hc : enc s (o.coins s) = c.core := (of_decide_eq_true hm).1
  rw [← hc, good s hs]

theorem result_sound (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed) (good : GoodOn enc dec o seeds)
    (c : Ciphertext Core Tag) (m : Bool)
    (h : tableDecrypt enc o seeds c = some m) : decrypt enc dec o c = some m := by
  unfold tableDecrypt at h
  cases hf : seeds.find? (matchesCipher enc o c) with
  | none => simp [hf] at h
  | some s =>
    have hm := List.find?_some hf
    have hs := List.mem_of_find?_eq_some hf
    have hd := matching_known_seed_decodes enc dec o seeds good c s hs hm
    simp only [hf, Option.map_some, Option.some.injEq] at h
    simp [decrypt,hd,hm,h]

theorem known_acceptance (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed) (good : GoodOn enc dec o seeds)
    (c : Ciphertext Core Tag) (s : Seed) (m : Bool)
    (hd : dec c.core = some s) (hs : s ∈ seeds)
    (ha : decrypt enc dec o c = some m) : tableDecrypt enc o seeds c = some m := by
  have hm : matchesCipher enc o c s = true := by
    by_contra hn
    simp [decrypt,hd,hn] at ha
  have hex : seeds.find? (matchesCipher enc o c) ≠ none := by
    intro hn
    exact ((List.find?_eq_none.mp hn) s hs) hm
  cases hf : seeds.find? (matchesCipher enc o c) with
  | none => exact (hex hf).elim
  | some t =>
    have ht := List.find?_some hf
    have htd := matching_known_seed_decodes enc dec o seeds good c t
      (List.mem_of_find?_eq_some hf) ht
    have hts : t = s := by rw [hd] at htd; exact (Option.some.inj htd).symm
    subst t
    simpa [tableDecrypt,hf,decrypt,hd,hm] using ha

theorem disagreement_requires_unqueried_acceptance
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed) (good : GoodOn enc dec o seeds)
    (c : Ciphertext Core Tag)
    (hne : decrypt enc dec o c ≠ tableDecrypt enc o seeds c) :
    ∃ s m, dec c.core = some s ∧ decrypt enc dec o c = some m ∧ s ∉ seeds := by
  cases hr : decrypt enc dec o c with
  | none =>
    cases ht : tableDecrypt enc o seeds c with
    | none => exact (hne (hr.trans ht.symm)).elim
    | some m =>
      have hh := result_sound enc dec o seeds good c m ht
      simp [hr] at hh
  | some m =>
    obtain ⟨s,hd,_⟩ := accepted_reencrypts enc dec o c m hr
    refine ⟨s,m,hd,rfl,?_⟩
    intro hs
    exact hne (hr.trans (known_acceptance enc dec o seeds good c s m hd hs hr).symm)

/- Connect the maintained cache invariant to the exact CCA table condition.
The equality of stored tapes and public oracle tapes is exposed, not hidden
inside a correctness premise. -/
omit [DecidableEq Core] [DecidableEq Tag] in
theorem good_on_of_cache [DecidableEq Seed]
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed)
    (cache : LazyOracle.Cache Seed Tape)
    (good : LazyOracle.GoodCache
      (fun s r => decide (dec (enc s r) ≠ some s)) cache)
    (present : ∀ s ∈ seeds, cache s = some (o.coins s)) : GoodOn enc dec o seeds := by
  intro s hs
  have h := good s (o.coins s) (present s hs)
  simpa using h

end NuSeal.NativeCCA.LocalTable
