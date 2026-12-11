import Theoretical.Transfer.CryptographicKernels

/-! # Actual first-verified-output selection

The search does not recognize good trials. It evaluates the executable final
checker and returns the first passing witness, or explicit failure.
-/
namespace NuSeal.VerifiedSearch
open FiniteRealLaw

variable {W : Type*}

def first (verify : W → Bool) : List W → Option W
  | [] => none
  | w :: rest => if verify w then some w else first verify rest

theorem first_some_sound (verify : W → Bool) (ws : List W) (w : W)
    (hw : first verify ws = some w) : verify w = true := by
  induction ws with
  | nil => simp [first] at hw
  | cons x xs ih =>
    by_cases hx : verify x = true
    · simp only [first, hx, ↓reduceIte, Option.some.injEq] at hw
      subst w
      exact hx
    · simp only [first, hx, Bool.false_eq_true, ↓reduceIte] at hw
      exact ih hw

theorem first_none_iff (verify : W → Bool) (ws : List W) :
    first verify ws = none ↔ ∀ w ∈ ws, verify w = false := by
  induction ws with
  | nil => simp [first]
  | cons x xs ih =>
    by_cases hx : verify x = true
    · simp [first, hx]
    · have hx' : verify x = false := Bool.eq_false_iff.mpr hx
      simp [first, hx', ih]

theorem first_isSome_iff (verify : W → Bool) (ws : List W) :
    (first verify ws).isSome = true ↔ ∃ w ∈ ws, verify w = true := by
  rw [Option.isSome_iff_ne_none, ne_eq, first_none_iff]
  simp only [not_forall, Bool.not_eq_false, exists_prop]

/-- Whole trial outputs are scanned in order; each final check is real. -/
def fromTrials {Trial : Type*} {R : Nat} (decode : Trial → W) (verify : W → Bool)
    (trials : Fin R → Trial) : Option W := first verify (List.ofFn (fun i => decode (trials i)))

theorem fromTrials_sound {Trial : Type*} {R : Nat} (decode : Trial → W) (verify : W → Bool)
    (trials : Fin R → Trial) (w : W) (hw : fromTrials decode verify trials = some w) :
    verify w = true := first_some_sound verify _ w hw

theorem fromTrials_isSome_iff {Trial : Type*} {R : Nat} (decode : Trial → W) (verify : W → Bool)
    (trials : Fin R → Trial) :
    (fromTrials decode verify trials).isSome = true ↔ ∃ i, verify (decode (trials i)) = true := by
  rw [fromTrials, first_isSome_iff]
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨w, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, hi⟩

/-- The probability is on the finite actual trial law; W may be an unbounded
integer-vector type and need not have a fictitious Fintype instance. -/
theorem returns_probability {Trial : Type*} [Fintype Trial] {R : Nat}
    (law : FiniteRealLaw (Fin R → Trial)) (decode : Trial → W) (verify : W → Bool) :
    law.prob (fun trials => (fromTrials decode verify trials).isSome = true) =
      law.prob (fun trials => ∃ i, verify (decode (trials i)) = true) := by
  congr 1
  funext trials
  exact propext (fromTrials_isSome_iff decode verify trials)

/-- The finite main theorem's success event is exactly a returned verified
answer, rather than a proof-side existential unavailable to the algorithm. -/
theorem returns_with_probability {Trial : Type*} [Fintype Trial] {R : Nat}
    (law : FiniteRealLaw (Fin R → Trial)) (decode : Trial → W) (verify : W → Bool)
    (p : ℝ) (h : p < law.prob (fun trials => ∃ i, verify (decode (trials i)) = true)) :
    p < law.prob (fun trials => (fromTrials decode verify trials).isSome = true) := by
  rw [returns_probability]
  exact h

end NuSeal.VerifiedSearch
