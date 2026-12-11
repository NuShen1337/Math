import Theoretical.CCA2.Sampling.NativeCCATwoStageLazy
import Theoretical.CCA2.Games.NativeCCAListHybrid

/-! The actual finite query-list collector for the direct CPA reduction.
It samples the adversary tape/context, independent challenge header and a
bounded oracle tape, then runs both stages with one persistent sparse cache.
It receives only the public encryptor and challenge core, not the target seed,
native challenge coins or decoder. Its output is a bounded padded seed list.
-/
namespace NuSeal.NativeCCA.ConcreteCollector
open FiniteRealLaw Interaction InteractionLazy TwoStageLazy

def padded {Seed : Type*} (q : Nat) (seeds : List Seed) : ListCPA.Queries Seed q :=
  fun i => seeds[i.val]?

theorem padded_hit_iff {Seed : Type*} {q : Nat} (seeds : List Seed)
    (hlen : seeds.length ≤ q) (target : Seed) :
    ListCPA.Contains (padded q seeds) target ↔ target ∈ seeds := by
  constructor
  · rintro ⟨i,hi⟩
    exact List.mem_of_getElem? hi
  · intro hm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
    have hb := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨⟨i,lt_of_lt_of_le hb hlen⟩,hi⟩

def packet {Core Tag : Type*} (core : Core) (header : Tag × Bool × Tag) : Ciphertext Core Tag :=
  ⟨core,header.1,header.2.1,header.2.2⟩

variable {Seed Tape Core Tag State Context : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]
  [Fintype Seed] [Fintype Tape] [Fintype Tag] [Fintype Context]
  {q0 d0 q1 d1 : Nat}

noncomputable def collector (context : FiniteRealLaw Context)
    (rows : FiniteRealLaw (Bundle Tape Tag)) (headers : FiniteRealLaw (Tag × Bool × Tag))
    (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag)
    (first : Context → Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : Context → State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (core : Core) : FiniteRealLaw (ListCPA.Queries Seed (q0+q1)) :=
  context.bind fun ctx => headers.bind fun header =>
    (rows.iid (q0+q1)).map fun tape =>
      (SparseCache.runTape (fun _ _ => false)
        (compileTwoStage enc fallback (packet core header) (first ctx) (second ctx)
          (fun _ seeds => padded (q0+q1) seeds)) [] tape).1

theorem collector_full_function_law (context : FiniteRealLaw Context)
    (rows : FiniteRealLaw (Bundle Tape Tag)) (headers : FiniteRealLaw (Tag × Bool × Tag))
    (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag)
    (first : Context → Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : Context → State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (core : Core) :
    collector context rows headers enc fallback first second core =
      context.bind (fun ctx => headers.bind fun header =>
        (ResidualOracle.completion rows LazyOracle.empty).map fun full =>
          padded (q0+q1)
            (fixedChallengeRun enc (oracles full) (packet core header) (first ctx) (second ctx)).2) := by
  unfold collector
  simp_rw [sparse_two_stage_law]

theorem collector_hit_probability (context : FiniteRealLaw Context)
    (rows : FiniteRealLaw (Bundle Tape Tag)) (headers : FiniteRealLaw (Tag × Bool × Tag))
    (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag)
    (first : Context → Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : Context → State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (core : Core) (target : Seed) :
    (collector context rows headers enc fallback first second core).prob
      (fun queries => ListCPA.Contains queries target) =
      context.expect (fun ctx => headers.expect fun header =>
        (ResidualOracle.completion rows LazyOracle.empty).prob fun full =>
          target ∈ (fixedChallengeRun enc (oracles full) (packet core header) (first ctx) (second ctx)).2) := by
  rw [collector_full_function_law]
  simp only [LazyOracle.prob_bind,prob_map]
  apply expect_congr
  intro ctx
  apply expect_congr
  intro header
  congr 1
  funext full
  exact propext (padded_hit_iff _
    (two_stage_query_list_length enc (oracles full) (packet core header) (first ctx) (second ctx)) target)

/-- The prior list-to-bit theorem instantiated with this executable bounded
collector, rather than an unspecified collector kernel. This remains a finite
experiment theorem: native circuit size and the real CCA coupling are separate. -/
theorem concrete_single_bit_bound {PK Coin BitCore : Type*}
    [Fintype PK] [Fintype Coin] [Fintype BitCore] [DecidableEq BitCore]
    {ell : Nat} [NeZero ell] (keys : FiniteRealLaw PK) (coins : FiniteRealLaw Coin)
    (enc : PK → Bool → Coin → BitCore) (context : FiniteRealLaw Context)
    (rows : FiniteRealLaw (Bundle (Fin ell → Coin) Tag))
    (headers : FiniteRealLaw (Tag × Bool × Tag)) (fallback : Bundle (Fin ell → Coin) Tag)
    (first : PK → Context → Program (Word ell) (Fin ell → Coin) (Fin ell → BitCore) Tag
      (FirstResult State) q0 d0)
    (second : PK → Context → State → Ciphertext (Fin ell → BitCore) Tag →
      Program (Word ell) (Fin ell → Coin) (Fin ell → BitCore) Tag Bool q1 d1) :
    let collect := fun pk core => collector context rows headers (encryptWord (enc pk))
      fallback (first pk) (second pk) core
    ∃ j : Fin ell, ListCPA.hitProbability keys (ListHybrid.wordEnc coins enc) collect ≤
      2 * ell * |signedAdvantage (ListHybrid.fixedBitLaw keys coins enc collect j false)
        (ListHybrid.fixedBitLaw keys coins enc collect j true) id| +
          ((q0+q1 : Nat) : ℝ) / (2 : ℝ)^ell := by
  exact ListHybrid.exists_fixed_coordinate keys coins enc _

end NuSeal.NativeCCA.ConcreteCollector
