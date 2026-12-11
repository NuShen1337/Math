import Theoretical.CCA2.Games.NativeCCAConcreteCollector

/-! Pointwise reprogramming of one unqueried seed row in the actual table
simulator. The no-hit event is measured on the common simulator's own path.
Decryption still uses its known list and complete-challenge exclusion.
-/
namespace NuSeal.NativeCCA.Reprogram
open Interaction InteractionLazy TwoStageLazy

variable {Seed Tape Core Tag Result : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]

omit [DecidableEq Seed] in
theorem retained_seeds (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {q d : Nat}
    (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed) :
    ∀ seed ∈ seeds, seed ∈ (runTable enc o challenge program seeds).2 := by
  induction program generalizing seeds with
  | done result => intro seed hs; exact hs
  | publicQuery req next ih =>
    intro seed hs
    exact ih (answer o req) (req.seed::seeds) seed (List.mem_cons_of_mem req.seed hs)
  | decryptQuery c next ih => exact ih (tableOracle enc o challenge seeds c) seeds

omit [DecidableEq Seed] in
theorem tableOracle_congr (enc : Seed → Tape → Core)
    (left right : Seed → Bundle Tape Tag) (seeds : List Seed)
    (h : ∀ seed ∈ seeds, left seed = right seed)
    (challenge : Option (Ciphertext Core Tag)) (c : Ciphertext Core Tag) :
    tableOracle enc (oracles left) challenge seeds c =
      tableOracle enc (oracles right) challenge seeds c := by
  have hf : seeds.find? (matchesCipher enc (oracles left) c) =
      seeds.find? (matchesCipher enc (oracles right) c) := by
    apply List.find?_congr
    intro seed hs
    simp only [matchesCipher,oracles,h seed hs]
    congr 1
  have ht : tableDecrypt enc (oracles left) seeds c = tableDecrypt enc (oracles right) seeds c := by
    unfold tableDecrypt
    rw [hf]
    cases hx : seeds.find? (matchesCipher enc (oracles right) c) with
    | none => rfl
    | some seed =>
      simp only [Option.map_some,oracles,h seed (List.mem_of_find?_eq_some hx)]
  simp only [tableOracle,ht]

omit [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag] in
theorem answer_congr (left right : Seed → Bundle Tape Tag) (req : Request Seed)
    (h : left req.seed = right req.seed) : answer (oracles left) req = answer (oracles right) req := by
  cases req <;> simp_all [answer,oracles,Request.seed]

omit [DecidableEq Seed] in
/-- Replacing the target row leaves the entire phase result and query list
unchanged on the original execution's no-hit event. -/
theorem phase_without_hit (enc : Seed → Tape → Core) (star : Seed)
    (left right : Seed → Bundle Tape Tag) (hoff : ∀ seed, seed ≠ star → left seed = right seed)
    (challenge : Option (Ciphertext Core Tag)) {q d : Nat}
    (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed)
    (hno : star ∉ (runTable enc (oracles right) challenge program seeds).2) :
    runTable enc (oracles left) challenge program seeds =
      runTable enc (oracles right) challenge program seeds := by
  induction program generalizing seeds with
  | done result => rfl
  | publicQuery req next ih =>
    have hn : req.seed ≠ star := by
      intro he
      apply hno
      exact retained_seeds enc (oracles right) challenge (next (answer (oracles right) req))
        (req.seed::seeds) star (by simp [he])
    have he := answer_congr left right req (hoff req.seed hn)
    simp only [runTable,he]
    exact ih (answer (oracles right) req) (req.seed::seeds) hno
  | decryptQuery c next ih =>
    have hrow : ∀ seed ∈ seeds, left seed = right seed := by
      intro seed hs
      apply hoff seed
      intro he
      apply hno
      exact retained_seeds enc (oracles right) challenge (.decryptQuery c next) seeds star (he ▸ hs)
    have he := tableOracle_congr enc left right seeds hrow challenge c
    simp only [runTable,he]
    exact ih (tableOracle enc (oracles right) challenge seeds c) seeds hno

omit [DecidableEq Seed] in
theorem two_stage_without_hit {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (star : Seed)
    (left right : Seed → Bundle Tape Tag) (hoff : ∀ seed, seed ≠ star → left seed = right seed)
    (challenge : Ciphertext Core Tag)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (hno : star ∉ (fixedChallengeRun enc (oracles right) challenge first second).2) :
    fixedChallengeRun enc (oracles left) challenge first second =
      fixedChallengeRun enc (oracles right) challenge first second := by
  let pre := runTable enc (oracles right) none first []
  have hnpre : star ∉ pre.2 := by
    intro hs
    exact hno (retained_seeds enc (oracles right) (some challenge)
      (second pre.1.2 challenge) pre.2 star hs)
  have hepre := phase_without_hit enc star left right hoff none first [] hnpre
  unfold fixedChallengeRun
  rw [hepre]
  exact phase_without_hit enc star left right hoff (some challenge)
    (second pre.1.2 challenge) pre.2 hno

def programRow (tape : Tape) (header : Tag × Bool × Tag) (hidden : Tag) (message : Bool) :
    Bundle Tape Tag :=
  (tape,header.1,message ^^ header.2.1,fun masked => if masked = header.2.1 then header.2.2 else hidden)

omit [DecidableEq Core] [DecidableEq Tag] in
theorem programmed_challenge (enc : Seed → Tape → Core) (full : Seed → Bundle Tape Tag)
    (star : Seed) (tape : Tape) (header : Tag × Bool × Tag) (hidden : Tag) (message : Bool) :
    encrypt enc (oracles (Function.update full star (programRow tape header hidden message))) star message =
      ConcreteCollector.packet (enc star tape) header := by
  rcases header with ⟨confirmation,masked,tag⟩
  cases message <;> cases masked <;> simp [encrypt,oracles,programRow,ConcreteCollector.packet]

/-- The programmed row uses the message selected by the common first-stage
execution. On no hit, the actual first-stage execution selects the same message,
so its honest challenge is exactly the supplied common packet. -/
theorem honest_table_equals_common_without_hit {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (full : Seed → Bundle Tape Tag) (star : Seed) (branch : Bool)
    (tape : Tape) (header : Tag × Bool × Tag) (hidden : Tag)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (hno : star ∉ (fixedChallengeRun enc (oracles full)
      (ConcreteCollector.packet (enc star tape) header) first second).2) :
    let message := chosen branch (runTable enc (oracles full) none first []).1.1
    let programmed := Function.update full star (programRow tape header hidden message)
    runTableCCA enc (oracles programmed) star branch first second =
      fixedChallengeRun enc (oracles full) (ConcreteCollector.packet (enc star tape) header) first second := by
  let message := chosen branch (runTable enc (oracles full) none first []).1.1
  let programmed := Function.update full star (programRow tape header hidden message)
  let packet := ConcreteCollector.packet (enc star tape) header
  have hoff : ∀ seed, seed ≠ star → programmed seed = full seed := by
    intro seed hs
    simp [programmed,hs]
  have hnpre : star ∉ (runTable enc (oracles full) none first []).2 := by
    intro hs
    exact hno (retained_seeds enc (oracles full) (some packet)
      (second (runTable enc (oracles full) none first []).1.2 packet)
      (runTable enc (oracles full) none first []).2 star hs)
  have hpre := phase_without_hit enc star programmed full hoff none first [] hnpre
  change runTableCCA enc (oracles programmed) star branch first second = _
  have hfixed := two_stage_without_hit enc star programmed full hoff packet first second hno
  have hh : runTableCCA enc (oracles programmed) star branch first second =
      fixedChallengeRun enc (oracles programmed) packet first second := by
    unfold runTableCCA fixedChallengeRun
    rw [hpre]
    dsimp only
    have he := programmed_challenge enc full star tape header hidden message
    rw [he]
  exact hh.trans hfixed

end NuSeal.NativeCCA.Reprogram
