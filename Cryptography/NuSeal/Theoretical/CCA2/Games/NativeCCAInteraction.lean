import Theoretical.CCA2.Implementation.NativeCCATagWitness

/-! Concrete interleaving of the four public oracle domains and decryption.
The public simulator has no secret decoder input. A separate ghost monitor
records actual correctness, seed-hit and hidden-tag events along that same
public execution. Random tapes are fixed before this deterministic semantics.
-/
namespace NuSeal.NativeCCA.Interaction

inductive Request (Seed : Type*) where
  | coins (seed : Seed)
  | confirm (seed : Seed)
  | pad (seed : Seed)
  | auth (seed : Seed) (masked : Bool)
  deriving DecidableEq

def Request.seed {Seed : Type*} : Request Seed → Seed
  | .coins seed | .confirm seed | .pad seed | .auth seed _ => seed

abbrev Reply (Tape Tag : Type*) := Sum Tape (Sum Tag Bool)

def answer {Seed Tape Tag : Type*} (o : Oracles Seed Tape Tag) : Request Seed → Reply Tape Tag
  | .coins seed => .inl (o.coins seed)
  | .confirm seed => .inr (.inl (o.confirm seed))
  | .pad seed => .inr (.inr (o.pad seed))
  | .auth seed masked => .inr (.inl (o.auth seed masked))

universe u v w x y
inductive Program (Seed : Type u) (Tape : Type v) (Core : Type w) (Tag : Type x)
    (Result : Type y) : Nat → Nat → Type (max u v w x y) where
  | done {q d : Nat} (result : Result) : Program Seed Tape Core Tag Result q d
  | publicQuery {q d : Nat} (request : Request Seed)
      (next : Reply Tape Tag → Program Seed Tape Core Tag Result q d) :
      Program Seed Tape Core Tag Result (q+1) d
  | decryptQuery {q d : Nat} (cipher : Ciphertext Core Tag)
      (next : Option Bool → Program Seed Tape Core Tag Result q d) :
      Program Seed Tape Core Tag Result q (d+1)

variable {Seed Tape Core Tag Result : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]

def tableOracle (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) (seeds : List Seed) (c : Ciphertext Core Tag) :
    Option Bool := if challenge = some c then none else tableDecrypt enc o seeds c

/-- Every public domain registers its seed. Repeated positions are retained;
this is the same Q-slot list permitted by the direct-list reduction. -/
def runTable (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {q d : Nat}
    (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed) : Result × List Seed :=
  match program with
  | .done result => (result,seeds)
  | .publicQuery req next => runTable enc o challenge (next (answer o req)) (req.seed::seeds)
  | .decryptQuery c next => runTable enc o challenge (next (tableOracle enc o challenge seeds c)) seeds

def runReal (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (challenge : Option (Ciphertext Core Tag)) {q d : Nat}
    (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed) : Result × List Seed :=
  match program with
  | .done result => (result,seeds)
  | .publicQuery req next => runReal enc dec o challenge (next (answer o req)) (req.seed::seeds)
  | .decryptQuery c next => runReal enc dec o challenge (next (decryptionOracle enc dec o challenge c)) seeds

structure Bad where
  correctness : Bool
  seedHit : Bool
  hiddenTag : Bool
  deriving DecidableEq

def clean (bad : Bad) : Prop := bad.correctness = false ∧ bad.hiddenTag = false

def tagSuccess (dec : Core → Option Seed) (o : Oracles Seed Tape Tag) (seeds : List Seed)
    (star : Seed) (challenge : Option (Ciphertext Core Tag)) (c : Ciphertext Core Tag) : Bool :=
  match TagWitness.select dec seeds star challenge c with
  | none => false
  | some (key,guess) => decide (TagWitness.value o key = guess)

def addPublic {R : Type*} (corr hit : Bool) (out : R × Bad) : R × Bad :=
  (out.1,⟨corr || out.2.correctness,hit || out.2.seedHit,out.2.hiddenTag⟩)

def addTag {R : Type*} (tag : Bool) (out : R × Bad) : R × Bad :=
  (out.1,⟨out.2.correctness,out.2.seedHit,tag || out.2.hiddenTag⟩)

def monitor (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed) :
    (Result × List Seed) × Bad :=
  match program with
  | .done result => ((result,seeds),⟨false,false,false⟩)
  | .publicQuery req next =>
    addPublic (decide (dec (enc req.seed (o.coins req.seed)) ≠ some req.seed))
      (decide (req.seed = star))
      (monitor enc dec o star challenge (next (answer o req)) (req.seed::seeds))
  | .decryptQuery c next =>
    addTag (tagSuccess dec o seeds star challenge c)
      (monitor enc dec o star challenge (next (tableOracle enc o challenge seeds c)) seeds)

/-- The simulator's complete result and query list do not depend on the
secret decoder or on success of any ghost test. -/
theorem monitor_public_eq (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed) :
    (monitor enc dec o star challenge program seeds).1 = runTable enc o challenge program seeds := by
  induction program generalizing seeds with
  | done result => rfl
  | publicQuery req next ih =>
    exact ih (answer o req) (req.seed::seeds)
  | decryptQuery c next ih =>
    exact ih (tableOracle enc o challenge seeds c) seeds

theorem decryption_agrees_without_tag (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed) (star : Seed) (message : Bool)
    (challenge : Option (Ciphertext Core Tag))
    (hc : ∀ ch, challenge = some ch → ch = encrypt enc o star message)
    (good : LocalTable.GoodOn enc dec o seeds) (c : Ciphertext Core Tag)
    (htag : tagSuccess dec o seeds star challenge c = false) :
    decryptionOracle enc dec o challenge c = tableOracle enc o challenge seeds c := by
  by_cases he : challenge = some c
  · simp [decryptionOracle,tableOracle,he]
  · by_contra hn
    have hraw : decrypt enc dec o c ≠ tableDecrypt enc o seeds c := by
      simpa only [decryptionOracle,tableOracle,he,↓reduceIte] using hn
    obtain ⟨s,m,hd,ha,hs⟩ :=
      LocalTable.disagreement_requires_unqueried_acceptance enc dec o seeds good c hraw
    have haccept : decryptionOracle enc dec o challenge c = some m := by
      simpa only [decryptionOracle,he,↓reduceIte] using ha
    have hunlisted : ∀ seed, dec c.core = some seed → seed ∉ seeds := by
      intro seed hseed
      have hh : seed = s := Option.some.inj (hseed.symm.trans hd)
      simpa only [hh] using hs
    obtain ⟨key,guess,hsel,_,hv⟩ := TagWitness.accepted_unlisted_witness
      enc dec o seeds star message m challenge hc c haccept hunlisted
    simp [tagSuccess,hsel,hv] at htag

/-- Pointwise first-discrepancy theorem for all four public domains and
adaptive decryption together. Only actually queried seeds need correctness;
seed hits are recorded but need not be excluded for this same-oracle step. -/
theorem real_eq_table_of_clean (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (message : Bool)
    (challenge : Option (Ciphertext Core Tag))
    (hc : ∀ ch, challenge = some ch → ch = encrypt enc o star message)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed)
    (good : LocalTable.GoodOn enc dec o seeds)
    (hsafe : clean (monitor enc dec o star challenge program seeds).2) :
    runReal enc dec o challenge program seeds = runTable enc o challenge program seeds ∧
      LocalTable.GoodOn enc dec o (runTable enc o challenge program seeds).2 := by
  induction program generalizing seeds with
  | done result => exact ⟨rfl,good⟩
  | publicQuery req next ih =>
    have hh : dec (enc req.seed (o.coins req.seed)) = some req.seed ∧
        clean (monitor enc dec o star challenge (next (answer o req)) (req.seed::seeds)).2 := by
      simpa [monitor,addPublic,clean,and_assoc] using hsafe
    have hg : LocalTable.GoodOn enc dec o (req.seed::seeds) := by
      intro seed hmem
      rcases List.mem_cons.mp hmem with he | hm
      · simpa only [he] using hh.1
      · exact good seed hm
    exact ih (answer o req) (req.seed::seeds) hg hh.2
  | decryptQuery c next ih =>
    have hh : tagSuccess dec o seeds star challenge c = false ∧
        clean (monitor enc dec o star challenge (next (tableOracle enc o challenge seeds c)) seeds).2 := by
      simpa [monitor,addTag,clean,and_comm,and_left_comm,and_assoc] using hsafe
    have he := decryption_agrees_without_tag enc dec o seeds star message challenge hc good c hh.1
    simp only [runReal,runTable,he]
    exact ih (tableOracle enc o challenge seeds c) seeds good hh.2

def merge (left right : Bad) : Bad :=
  ⟨left.correctness || right.correctness,left.seedHit || right.seedHit,
    left.hiddenTag || right.hiddenTag⟩

theorem clean_merge (left right : Bad) : clean (merge left right) ↔ clean left ∧ clean right := by
  simp [clean,merge,and_assoc,and_left_comm]

abbrev FirstResult (State : Type*) := (Bool × Bool) × State

def chosen (branch : Bool) (messages : Bool × Bool) : Bool :=
  if branch then messages.2 else messages.1

/-- The honest-challenge table hybrid, retaining both the first-stage state
and the same public-query list into the second stage. -/
def runTableCCA {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    Bool × List Seed :=
  let pre := runTable enc o none first []
  let challenge := encrypt enc o star (chosen branch pre.1.1)
  runTable enc o (some challenge) (second pre.1.2 challenge) pre.2

def runRealCCA {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    Bool × List Seed :=
  let pre := runReal enc dec o none first []
  let challenge := encrypt enc o star (chosen branch pre.1.1)
  runReal enc dec o (some challenge) (second pre.1.2 challenge) pre.2

def monitorCCA {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    (Bool × List Seed) × Bad :=
  let pre := runTable enc o none first []
  let challenge := encrypt enc o star (chosen branch pre.1.1)
  let firstBad := (monitor enc dec o star none first []).2
  let post := monitor enc dec o star (some challenge) (second pre.1.2 challenge) pre.2
  (post.1,merge firstBad post.2)

theorem monitorCCA_public_eq {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    (monitorCCA enc dec o star branch first second).1 = runTableCCA enc o star branch first second := by
  simp only [monitorCCA,runTableCCA,monitor_public_eq]

/-- Both adaptive stages, all public domains, retained state and query table,
actual honest challenge generation, and exact complete-challenge exclusion.
This is the same-oracle table hybrid; challenge reprogramming and its finite
probability bounds are still a separate game connection. -/
theorem two_stage_real_eq_table {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (hsafe : clean (monitorCCA enc dec o star branch first second).2) :
    runRealCCA enc dec o star branch first second = runTableCCA enc o star branch first second := by
  let pre := runTable enc o none first []
  let challenge := encrypt enc o star (chosen branch pre.1.1)
  have hh : clean (monitor enc dec o star none first []).2 ∧
      clean (monitor enc dec o star (some challenge) (second pre.1.2 challenge) pre.2).2 := by
    exact (clean_merge _ _).mp hsafe
  have hg : LocalTable.GoodOn enc dec o [] := by
    intro seed hs
    simp at hs
  have hp := real_eq_table_of_clean enc dec o star false none
    (by intro ch h; cases h) first [] hg hh.1
  have hpost := real_eq_table_of_clean enc dec o star (chosen branch pre.1.1)
    (some challenge) (by intro ch h; exact (Option.some.inj h).symm)
    (second pre.1.2 challenge) pre.2 hp.2 hh.2
  unfold runRealCCA runTableCCA
  rw [hp.1]
  exact hpost.1

/-- An actual final discrepancy entails an actual recorded bad event, not an
assumed pointwise oracle-agreement premise. -/
theorem two_stage_discrepancy {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (hne : runRealCCA enc dec o star branch first second ≠
      runTableCCA enc o star branch first second) :
    (monitorCCA enc dec o star branch first second).2.correctness = true ∨
      (monitorCCA enc dec o star branch first second).2.hiddenTag = true := by
  by_contra hn
  have hc : clean (monitorCCA enc dec o star branch first second).2 := by
    simpa [clean] using hn
  exact hne (two_stage_real_eq_table enc dec o star branch first second hc)

end NuSeal.NativeCCA.Interaction
