import Theoretical.Probability.IsolationMenu
import MathlibImports

/-!
The executable source-to-point bridge of §§3 and 9.3. Hashing and masking
operate on the finite bit encoding; no assertion about the integer norm is
made. The isolated witness occurs only in proof conclusions. Source programs
receive the verifier, the full affine tape/menu outcome, and the mask.
-/
namespace NuSeal
open FiniteRealLaw

/-- One full menu-and-affine-tape outcome, with no discarded unused rows. -/
abbrev IsolationOutcome (ell : ℕ) :=
  Fin (isolationMenuLength ell) × AffineHashTape ell (isolationMenuLength ell)

/-- The finite solution set of an executable total verifier. This is a
mathematical counting interface, not an input required by the source program. -/
def verifierSolutions {ell : ℕ} (verify : BinaryWord ell → Bool) :
    Finset (BinaryWord ell) := Finset.univ.filter (fun u => verify u = true)

@[simp] theorem mem_verifierSolutions {ell : ℕ} (verify : BinaryWord ell → Bool)
    (u : BinaryWord ell) : u ∈ verifierSolutions verify ↔ verify u = true := by
  simp [verifierSolutions]

/-- A slice of an explicit finite set: membership and the chosen hash prefix. -/
def slicedSetVerifier {ell : ℕ} (W : Finset (BinaryWord ell))
    (h : IsolationOutcome ell) (u : BinaryWord ell) : Bool :=
  decide (u ∈ W) && decide
    (affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 u = 0)

/-- The actual executable source slice needs only the original verifier. -/
def slicedSourceVerifier {ell : ℕ} (verify : BinaryWord ell → Bool)
    (h : IsolationOutcome ell) (u : BinaryWord ell) : Bool :=
  verify u && decide
    (affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 u = 0)

/-- Mask at the encoding layer, before invoking the original source verifier. -/
def maskedSetVerifier {ell : ℕ} (W : Finset (BinaryWord ell))
    (h : IsolationOutcome ell) (eta u : BinaryWord ell) : Bool :=
  slicedSetVerifier W h (u + eta)

/-- Executable masked source, with no isolated-witness argument. -/
def maskedSourceVerifier {ell : ℕ} (verify : BinaryWord ell → Bool)
    (h : IsolationOutcome ell) (eta u : BinaryWord ell) : Bool :=
  slicedSourceVerifier verify h (u + eta)

/-- A point verifier on the entire bit domain: there is deliberately no
source-canonicality check on its point or input. -/
def pointVerifier {ell : ℕ} (p u : BinaryWord ell) : Bool := decide (u = p)

@[simp] theorem pointVerifier_self {ell : ℕ} (p : BinaryWord ell) :
    pointVerifier p p = true := by simp [pointVerifier]

theorem slicedSourceVerifier_eq_set {ell : ℕ} (verify : BinaryWord ell → Bool)
    (h : IsolationOutcome ell) :
    slicedSourceVerifier verify h = slicedSetVerifier (verifierSolutions verify) h := by
  funext u
  simp [slicedSourceVerifier, slicedSetVerifier]

theorem maskedSourceVerifier_eq_set {ell : ℕ} (verify : BinaryWord ell → Bool)
    (h : IsolationOutcome ell) (eta : BinaryWord ell) :
    maskedSourceVerifier verify h eta = maskedSetVerifier (verifierSolutions verify) h eta := by
  funext u
  exact congrFun (slicedSourceVerifier_eq_set verify h) (u + eta)

/-- The count-one event names a unique witness only in the proof. -/
theorem isolationCount_one_iff {ell : ℕ} (W : Finset (BinaryWord ell))
    (h : IsolationOutcome ell) :
    isolationCount W h = 1 ↔ ∃! w, w ∈ W ∧
      affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 w = 0 := by
  classical
  unfold isolationCount affineRetainedCount retainedCount
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨w, hw⟩
    have hm : ∀ u, u ∈ W ∧
        affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 u = 0 ↔
        u = w := by
      intro u
      have := Finset.ext_iff.mp hw u
      simpa only [Finset.mem_filter, Finset.mem_singleton] using this
    exact ⟨w, (hm w).mpr rfl, fun u hu => (hm u).mp hu⟩
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨huniq u, fun hu => hu ▸ hw⟩

/-- Addition on these binary words is XOR, hence the same mask is its inverse.
The proof also covers the empty word (`ell = 0`). -/
theorem binaryWord_add_self {ell : ℕ} (u : BinaryWord ell) : u + u = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (u i)

theorem binaryWord_mask_involutive {ell : ℕ} (eta : BinaryWord ell) :
    Function.Involutive (fun u : BinaryWord ell => u + eta) := by
  intro u
  change (u + eta) + eta = u
  rw [add_assoc, binaryWord_add_self, add_zero]

theorem binaryWord_mask_eq_iff {ell : ℕ} (u eta w : BinaryWord ell) :
    u + eta = w ↔ u = w + eta := by
  constructor
  · intro h
    have := congrArg (fun v : BinaryWord ell => v + eta) h
    simpa only [binaryWord_mask_involutive eta u] using this
  · intro h
    rw [h]
    exact binaryWord_mask_involutive eta w

/-- A singleton slice is the corresponding point function on every input. -/
theorem slicedSetVerifier_eq_point {ell : ℕ} (W : Finset (BinaryWord ell))
    (h : IsolationOutcome ell) (w : BinaryWord ell)
    (hw : w ∈ W ∧
      affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 w = 0)
    (huniq : ∀ u, u ∈ W ∧
      affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 u = 0 → u = w) :
    slicedSetVerifier W h = pointVerifier w := by
  funext u
  have he : (u ∈ W ∧
      affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 u = 0) ↔
      u = w := ⟨huniq u, fun hu => hu ▸ hw⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [slicedSetVerifier, pointVerifier, Bool.and_eq_true, decide_eq_true_eq] using he

/-- Exact all-input equality is the premise required by the source iO switch. -/
theorem isolated_maskedSetVerifier_eq_point {ell : ℕ} (W : Finset (BinaryWord ell))
    (h : IsolationOutcome ell) (hisolated : isolationCount W h = 1) :
    ∃! w, (w ∈ W ∧
      affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 w = 0) ∧
      ∀ eta, maskedSetVerifier W h eta = pointVerifier (w + eta) := by
  obtain ⟨w, hw, huniq⟩ := (isolationCount_one_iff W h).mp hisolated
  refine ⟨w, ⟨hw, ?_⟩, fun u hu => huniq u hu.1⟩
  intro eta
  funext u
  change slicedSetVerifier W h (u + eta) = pointVerifier (w + eta) u
  rw [slicedSetVerifier_eq_point W h w hw huniq]
  simp only [pointVerifier, binaryWord_mask_eq_iff]

/-- Verifier-based source programs get the same bridge without enumerating or
receiving a solution; the witness and uniqueness are entirely proof-side. -/
theorem isolated_maskedSourceVerifier_eq_point {ell : ℕ}
    (verify : BinaryWord ell → Bool) (h : IsolationOutcome ell)
    (hisolated : isolationCount (verifierSolutions verify) h = 1) :
    ∃! w, (verify w = true ∧
      affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1) h.2 w = 0) ∧
      ∀ eta, maskedSourceVerifier verify h eta = pointVerifier (w + eta) := by
  simpa only [maskedSourceVerifier_eq_set, mem_verifierSolutions] using
    isolated_maskedSetVerifier_eq_point (verifierSolutions verify) h hisolated

/-- An executable outer bit-list parser. It rejects exactly wrong lengths;
it does not check whether a point is a canonical source witness. -/
def parseBinaryWord (ell : ℕ) (raw : List (ZMod 2)) : Option (BinaryWord ell) :=
  if h : raw.length = ell then
    some (fun i => raw[i.val]'(by omega))
  else none

theorem parseBinaryWord_eq_none_iff (ell : ℕ) (raw : List (ZMod 2)) :
    parseBinaryWord ell raw = none ↔ raw.length ≠ ell := by
  unfold parseBinaryWord
  split <;> simp_all

/-- Every fixed-length word has a raw representation accepted by the shared
parser, including the empty word and every source-noncanonical point. -/
@[simp] theorem parseBinaryWord_ofFn {ell : ℕ} (p : BinaryWord ell) :
    parseBinaryWord ell (List.ofFn p) = some p := by
  simp [parseBinaryWord]

/-- A common outer parser checks raw format/length only. Source-specific
canonicality belongs inside `verify`, after removing the mask. -/
def parseWordAndRun {Raw : Type*} {ell : ℕ}
    (parse : Raw → Option (BinaryWord ell)) (program : BinaryWord ell → Bool)
    (raw : Raw) : Bool :=
  match parse raw with
  | none => false
  | some u => program u

@[simp] theorem parseWordAndRun_reject {Raw : Type*} {ell : ℕ}
    (parse : Raw → Option (BinaryWord ell)) (program : BinaryWord ell → Bool)
    (raw : Raw) (hbad : parse raw = none) : parseWordAndRun parse program raw = false := by
  simp [parseWordAndRun, hbad]

/-- The raw point branch accepts its own representation for every target,
without inheriting any source encoding guard. -/
@[simp] theorem raw_pointVerifier_self {ell : ℕ} (p : BinaryWord ell) :
    parseWordAndRun (parseBinaryWord ell) (pointVerifier p) (List.ofFn p) = true := by
  simp [parseWordAndRun]

/-- Common parsing lifts equality to every raw input, including malformed ones. -/
theorem isolated_raw_source_eq_point {Raw : Type*} {ell : ℕ}
    (parse : Raw → Option (BinaryWord ell)) (verify : BinaryWord ell → Bool)
    (h : IsolationOutcome ell)
    (hisolated : isolationCount (verifierSolutions verify) h = 1) :
    ∃ w, verify w = true ∧ ∀ eta,
      parseWordAndRun parse (maskedSourceVerifier verify h eta) =
        parseWordAndRun parse (pointVerifier (w + eta)) := by
  obtain ⟨w, hw, _⟩ := isolated_maskedSourceVerifier_eq_point verify h hisolated
  exact ⟨w, hw.1.1, fun eta => congrArg (parseWordAndRun parse) (hw.2 eta)⟩

/-- Concrete all-raw-bit-list equality. Both branches reject incorrect
lengths; at the correct length equality holds without extra point guards. -/
theorem isolated_raw_binary_source_eq_point {ell : ℕ}
    (verify : BinaryWord ell → Bool) (h : IsolationOutcome ell)
    (hisolated : isolationCount (verifierSolutions verify) h = 1) :
    ∃ w, verify w = true ∧ ∀ eta,
      parseWordAndRun (parseBinaryWord ell) (maskedSourceVerifier verify h eta) =
        parseWordAndRun (parseBinaryWord ell) (pointVerifier (w + eta)) :=
  isolated_raw_source_eq_point (parseBinaryWord ell) verify h hisolated

/-- An accepted masked output can always be unmasked and checked by the
original source verifier, even on a non-isolating slice. -/
theorem maskedSourceVerifier_sound {ell : ℕ} (verify : BinaryWord ell → Bool)
    (h : IsolationOutcome ell) (eta u : BinaryWord ell)
    (hu : maskedSourceVerifier verify h eta u = true) : verify (u + eta) = true := by
  simp only [maskedSourceVerifier, slicedSourceVerifier, Bool.and_eq_true] at hu
  exact hu.1

/-- Full independent mask experiment; every bad slice and every mask remain. -/
noncomputable def maskedIsolationLaw (ell : ℕ) :
    FiniteRealLaw (IsolationOutcome ell × BinaryWord ell) :=
  (isolationLaw ell).joint (fun _ => uniform (BinaryWord ell))

/-- Adding the independent mask leaves isolation mass exactly unchanged. -/
theorem maskedIsolationLaw_isolation_probability {ell : ℕ}
    (W : Finset (BinaryWord ell)) :
    (maskedIsolationLaw ell).prob (fun s => isolationCount W s.1 = 1) =
      (isolationLaw ell).prob (fun h => isolationCount W h = 1) := by
  unfold maskedIsolationLaw
  exact joint_first_marginal (isolationLaw ell)
    (fun _ => uniform (BinaryWord ell)) (fun h => isolationCount W h = 1)

/-- The actual joint hash-and-mask experiment satisfies P10 with no caller
isolation-probability assumption. -/
theorem masked_affine_isolation_probability {ell : ℕ}
    (W : Finset (BinaryWord ell)) (hW : W.Nonempty) :
    (3 : ℝ) / (16 * (isolationMenuLength ell : ℝ)) ≤
      (maskedIsolationLaw ell).prob (fun s => isolationCount W s.1 = 1) := by
  rw [maskedIsolationLaw_isolation_probability]
  exact affine_isolation_probability W hW

/-- P11 in the same F₂ representation used by the executable affine verifier. -/
theorem uniform_binaryWord_mask {ell : ℕ} (w : BinaryWord ell) :
    (uniform (BinaryWord ell)).map (fun eta => w + eta) = uniform (BinaryWord ell) :=
  uniform_map_equiv (Equiv.addLeft w)

/-- Exact target averaging for any real test, with no hit-probability loss. -/
theorem uniform_binaryWord_mask_expect {ell : ℕ} (w : BinaryWord ell)
    (test : BinaryWord ell → ℝ) :
    (uniform (BinaryWord ell)).expect (fun eta => test (w + eta)) =
      (uniform (BinaryWord ell)).expect test := by
  rw [← expect_map, uniform_binaryWord_mask]

/-- Exact target averaging for every event, including zero-length words. -/
theorem uniform_binaryWord_mask_prob {ell : ℕ} (w : BinaryWord ell)
    (G : BinaryWord ell → Prop) :
    (uniform (BinaryWord ell)).prob (fun eta => G (w + eta)) =
      (uniform (BinaryWord ell)).prob G := by
  rw [← prob_map, uniform_binaryWord_mask]

/-- The iO-facing bridge includes exact functionality and exact uniformity in
one interface. The source algorithm never receives the existential witness. -/
theorem isolated_source_point_bridge {ell : ℕ}
    (verify : BinaryWord ell → Bool) (h : IsolationOutcome ell)
    (hisolated : isolationCount (verifierSolutions verify) h = 1) :
    ∃ w, verify w = true ∧
      (∀ eta, maskedSourceVerifier verify h eta = pointVerifier (w + eta)) ∧
      (uniform (BinaryWord ell)).map (fun eta => w + eta) = uniform (BinaryWord ell) := by
  obtain ⟨w, hw, _⟩ := isolated_maskedSourceVerifier_eq_point verify h hisolated
  exact ⟨w, hw.1.1, hw.2, uniform_binaryWord_mask w⟩

/-- §9.3's complete-output comparison, averaged over the actual independent
mask. `hio` is still a primitive-security obligation for a regenerated full
public view and its test; exact functional equality discharges its premise.
The simulated point branch is uniform over all words. Source and point outputs
remain separate kernels, so functional equality does not identify iO coins or
assert equality of the two cryptographic output distributions. -/
theorem isolated_source_point_comparison {ell : ℕ} {Out : Type*} [Fintype Out]
    (verify : BinaryWord ell → Bool) (h : IsolationOutcome ell)
    (hisolated : isolationCount (verifierSolutions verify) h = 1)
    (source point : BinaryWord ell → FiniteRealLaw Out) (test : Out → Bool)
    (delta : ℝ)
    (hio : ∀ eta p, maskedSourceVerifier verify h eta = pointVerifier p →
      |(source eta).prob (fun out => test out = true) -
        (point p).prob (fun out => test out = true)| ≤ delta) :
    |((uniform (BinaryWord ell)).joint source).prob (fun out => test out.2 = true) -
      ((uniform (BinaryWord ell)).joint point).prob (fun out => test out.2 = true)| ≤ delta := by
  obtain ⟨w, _, heq, _⟩ := isolated_source_point_bridge verify h hisolated
  rw [prob_joint, prob_joint]
  have havg := (uniform (BinaryWord ell)).expect_abs_sub_le_const
    (fun eta => (source eta).prob (fun out => test out = true))
    (fun eta => (point (w + eta)).prob (fun out => test out = true)) delta
    (fun eta => hio eta (w + eta) (heq eta))
  rw [uniform_binaryWord_mask_expect w
    (fun p => (point p).prob (fun out => test out = true))] at havg
  exact havg

end NuSeal
