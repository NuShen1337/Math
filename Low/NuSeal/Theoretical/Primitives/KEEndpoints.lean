import Theoretical.Primitives.OTSupport
import Theoretical.Recovery.FixedKeyExtraction
import MathlibImports

namespace NuSeal
open FiniteRealLaw
open scoped BigOperators

namespace TwoMessageOT

/-- One primitive sender choice per fixed first message serves all payloads
and all permitted tests. In particular it cannot vary from probe to probe. -/
theorem exists_common_sender_choices
    {RT ST K V : Type*} [Fintype ST] [Nonempty ST] [Fintype V]
    {length : Nat} (ot : TwoMessageOT RT ST K V)
    (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.SenderBound allowed rho) (keys : Fin length → K) :
    ∃ choices : Fin length → Bool, ∀ i, ∀ payload payload' : Bool → Bool,
      payload (choices i) = payload' (choices i) → ∀ test : V → Bool, allowed test →
        |(ot.senderLaw (keys i) payload).testAcceptance test -
          (ot.senderLaw (keys i) payload').testAcceptance test| ≤ rho := by
  classical
  choose choices hchoices using (fun i => hsecurity (keys i))
  exact ⟨choices, hchoices⟩

end TwoMessageOT

namespace KE

def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

def parity {length : Nat} (w y : Fin length → Bool) : Bool :=
  decide ((∑ i, fieldBit (w i) * fieldBit (y i)) = 1)

def unitProbe {length : Nat} (j : Fin length) : Fin length → Bool :=
  fun i => decide (i = j)

/-- Semantic function of the one common total KE graph, including its
validity bit via `Option`: `none` is the invalid-witness output. -/
def evaluate {length : Nat} (verify : (Fin length → Bool) → Bool)
    (w : Fin length → Bool) (message : Bool) (probe : Fin length → Bool) : Option Bool :=
  if verify w then some (if probe = (fun _ => false) then message else parity w probe)
  else none

theorem parity_unit {length : Nat} (w : Fin length → Bool) (j : Fin length) :
    parity w (unitProbe j) = w j := by
  unfold parity unitProbe
  have hsum : (∑ i, fieldBit (w i) * fieldBit (decide (i = j))) = fieldBit (w j) := by
    simp [fieldBit]
  rw [hsum]
  cases h : w j <;> simp [fieldBit]

theorem unitProbe_ne_zero {length : Nat} (j : Fin length) :
    unitProbe j ≠ (fun _ => false) := by
  intro h
  have hj := congrFun h j
  simp [unitProbe] at hj

theorem evaluate_baseline {length : Nat} (verify : (Fin length → Bool) → Bool)
    (w : Fin length → Bool) (b : Bool) :
    evaluate verify w b (fun _ => false) = if verify w then some b else none := by
  simp [evaluate]

theorem evaluate_probe {length : Nat} (verify : (Fin length → Bool) → Bool)
    (w : Fin length → Bool) (j : Fin length) :
    evaluate verify w false (unitProbe j) = if verify w then some (w j) else none := by
  simp [evaluate, unitProbe_ne_zero, parity_unit]

abbrev Query (length : Nat) := Bool ⊕ Fin length

def queryOutput {length : Nat} (verify : (Fin length → Bool) → Bool)
    (w : Fin length → Bool) : Query length → Option Bool
  | Sum.inl b => evaluate verify w b (fun _ => false)
  | Sum.inr j => evaluate verify w false (unitProbe j)

/-- Two endpoint comparisons with one identical ideal law yield a mean gap
at most twice the endpoint error. This compares means, not query failure events. -/
theorem common_ideal_mean_bound {Out : Type*} [Fintype Out]
    (real0 real1 ideal : FiniteRealLaw Out) (test : Out → Bool) (beta : ℝ)
    (h0 : |real0.testAcceptance test - ideal.testAcceptance test| ≤ beta)
    (h1 : |real1.testAcceptance test - ideal.testAcceptance test| ≤ beta) :
    |real0.testAcceptance test - real1.testAcceptance test| ≤ 2 * beta := by
  have htriangle := abs_sub_le (real0.testAcceptance test)
    (ideal.testAcceptance test) (real1.testAcceptance test)
  have h1' : |ideal.testAcceptance test - real1.testAcceptance test| ≤ beta := by
    simpa only [abs_sub_comm] using h1
  linarith

/-- All invalid-baseline and valid-probe premises of the deterministic
extractor follow from the actual KE function and one shared simulator.
The endpoint bounds themselves must be proved from the primitive hybrids. -/
theorem shared_selector_mean_bounds {Out : Type*} [Fintype Out] {length : Nat}
    (verify : (Fin length → Bool) → Bool) (selector : Fin length → Bool)
    (realLaw : Query length → FiniteRealLaw Out)
    (simulator : Option Bool → FiniteRealLaw Out) (test : Out → Bool) (beta : ℝ)
    (hendpoint : ∀ query,
      |(realLaw query).testAcceptance test -
        (simulator (queryOutput verify selector query)).testAcceptance test| ≤ beta) :
    (verify selector ≠ true →
      |(realLaw (Sum.inl true)).testAcceptance test -
        (realLaw (Sum.inl false)).testAcceptance test| ≤ 2 * beta) ∧
    (∀ j, verify selector = true →
      |(realLaw (Sum.inr j)).testAcceptance test -
        (realLaw (Sum.inl (selector j))).testAcceptance test| ≤ 2 * beta) := by
  constructor
  · intro hinvalid
    have h0 := hendpoint (Sum.inl true)
    have h1 := hendpoint (Sum.inl false)
    simp [queryOutput, evaluate_baseline, hinvalid] at h0 h1
    exact common_ideal_mean_bound _ _ _ test beta h0 h1
  · intro j hvalid
    have h0 := hendpoint (Sum.inr j)
    have h1 := hendpoint (Sum.inl (selector j))
    simp [queryOutput, evaluate_probe, evaluate_baseline, hvalid] at h0 h1
    exact common_ideal_mean_bound _ _ _ test beta h0 h1

end KE
end NuSeal
