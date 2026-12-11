import Theoretical.Transfer.Negligible
import MathlibImports

/-!
# Uniform primitive envelopes from security against nonuniform families

The selection below uses one advice/program choice at each security index.
It is justified only by the supplied security quantifier over all admissible
nonuniform families. Probability algebra alone, or security restricted to
uniform algorithms, does not supply that quantifier. The concrete compiler
must independently prove the same resource bound for every selected member.
-/
noncomputable section
namespace NuSeal.NonuniformSecurityEnvelope

variable {A : Nat → Type*} (allowed : ∀ n, A n → Prop) (gap : ∀ n, A n → ℝ)

def UniformDecay : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n, N≤n → ∀ a, allowed n a →
    |gap n a| ≤ 1/((n : ℝ)+1)^k

/-- Choosing a different bounded program/advice at every n is precisely the
step requiring accepted nonuniform security. No randomness independence is used. -/
theorem uniformDecay_of_nonuniform
    (base : ∀ n, A n) (hbase : ∀ n, allowed n (base n))
    (hsecurity : ∀ f : (∀ n, A n), (∀ n, allowed n (f n)) →
      Negligible (fun n => gap n (f n))) : UniformDecay allowed gap := by
  classical
  intro k
  by_contra h
  push Not at h
  let bad (n : Nat) (a : A n) := allowed n a ∧ 1/((n : ℝ)+1)^k < |gap n a|
  let chosen (n : Nat) : A n :=
    if hx : ∃ a, bad n a then Classical.choose hx else base n
  have hadmissible : ∀ n, allowed n (chosen n) := by
    intro n
    dsimp only [chosen]
    split_ifs with hx
    · exact (Classical.choose_spec hx).1
    · exact hbase n
  obtain ⟨N,hN⟩ := hsecurity chosen hadmissible k
  obtain ⟨n,hn,a,ha,hbad⟩ := h N
  have hex : ∃ a, bad n a := ⟨a,ha,hbad⟩
  have hchosen : 1/((n : ℝ)+1)^k < |gap n (chosen n)| := by
    dsimp only [chosen]
    rw [dite_eq_left hex]
    exact (Classical.choose_spec hex).2
  exact (not_lt_of_ge (hN n hn)) hchosen

/-- Adding zero handles empty finite-index admissible sets without a partial
supremum. No finiteness or maximum-attainment assumption is needed. -/
def values (n : Nat) : Set ℝ := {x | x=0 ∨ ∃ a, allowed n a ∧ x=|gap n a|}

def envelope (n : Nat) : ℝ := sSup (values allowed gap n)

theorem values_nonempty (n : Nat) : (values allowed gap n).Nonempty := ⟨0,Or.inl rfl⟩

theorem values_bddAbove (hbounded : ∀ n a, allowed n a → |gap n a| ≤ 1) (n : Nat) :
    BddAbove (values allowed gap n) := by
  refine ⟨1,?_⟩
  intro x hx
  rcases hx with rfl | ⟨a,ha,rfl⟩
  · norm_num
  · exact hbounded n a ha

theorem envelope_nonneg (hbounded : ∀ n a, allowed n a → |gap n a| ≤ 1) (n : Nat) :
    0 ≤ envelope allowed gap n :=
  le_csSup (values_bddAbove allowed gap hbounded n) (Or.inl rfl)

theorem le_envelope (hbounded : ∀ n a, allowed n a → |gap n a| ≤ 1)
    (n : Nat) (a : A n) (ha : allowed n a) : |gap n a| ≤ envelope allowed gap n :=
  le_csSup (values_bddAbove allowed gap hbounded n) (Or.inr ⟨a,ha,rfl⟩)

/-- One negligible real envelope covers every admitted parameter/advice value
at every index. Only the finite prefix can depend on the requested exponent. -/
theorem envelope_negligible
    (hbounded : ∀ n a, allowed n a → |gap n a| ≤ 1)
    (hdecay : UniformDecay allowed gap) : Negligible (envelope allowed gap) := by
  intro k
  obtain ⟨N,hN⟩ := hdecay k
  refine ⟨N,fun n hn => ?_⟩
  rw [abs_of_nonneg (envelope_nonneg allowed gap hbounded n)]
  apply csSup_le (values_nonempty allowed gap n)
  intro x hx
  rcases hx with rfl | ⟨a,ha,rfl⟩
  · positivity
  · exact hN n hn a ha

theorem exists_negligible_uniform_envelope
    (base : ∀ n, A n) (hbase : ∀ n, allowed n (base n))
    (hbounded : ∀ n a, allowed n a → |gap n a| ≤ 1)
    (hsecurity : ∀ f : (∀ n, A n), (∀ n, allowed n (f n)) →
      Negligible (fun n => gap n (f n))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧
      (∀ n, 0≤rho n) ∧ ∀ n a, allowed n a → |gap n a|≤rho n :=
  ⟨envelope allowed gap,
    envelope_negligible allowed gap hbounded (uniformDecay_of_nonuniform allowed gap base hbase hsecurity),
    envelope_nonneg allowed gap hbounded,le_envelope allowed gap hbounded⟩

end NuSeal.NonuniformSecurityEnvelope
