import Theoretical.Transfer.Classical.EncodedINDClassicalMean
import Theoretical.Transfer.SparseRoleCoverage

/-! The finite-useful-mass conclusion of T2 implies absolute two-stage IND
negligibility. This adapter exposes its useful-mass premise, which the native
conditional root discharges using the constructed polynomial decoder. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDClassical.Asymptotic
open EncodedOracleDAG FiniteRealLaw WrapperResources

variable {Pub Desc Cipher : Nat → Type*}
  [∀ N, Fintype (Pub N)] [∀ N, Fintype (Desc N)] [∀ N, Fintype (Cipher N)]
  {p k s L : Nat → Nat}
  (keyLaw : ∀ N, FiniteRealLaw (Pub N))
  (H : ∀ N, Pub N → FiniteRealLaw (Desc N))
  (base : ∀ N, Pub N × Desc N → KernelOrientedSampler.Experiment (L N) (Cipher N))
  (encodePublic : ∀ N, Pub N × Desc N → Bits (p N))
  (encodeCipher : ∀ N, OrientedSampler.Ciphertext (L N) (Cipher N) → Bits (k N))
  (A : ∀ N, Adversary (p N) (k N) (s N))

def advantage (N : Nat) : ℝ :=
  Average.indMean (keyLaw N) (H N) (base N) (encodePublic N) (encodeCipher N) (A N)

def sign (N : Nat) : Bool :=
  Average.sign (keyLaw N) (H N) (base N) (encodePublic N) (encodeCipher N) (A N)

def experiments (N : Nat) :=
  Average.experiments (base N) (encodePublic N) (encodeCipher N) (A N)
    (sign keyLaw H base encodePublic encodeCipher A N)

def goodMassIndices (C d : Nat) : Set Nat :=
  {N | ActualRoleLegalIndex N ∧
    (inverseThreshold C d N : ℝ) ≤ (FiniteRealLaw.freshContext (keyLaw N) (H N)).prob
      (PublicExtraction.Good (experiments keyLaw H base encodePublic encodeCipher A N)
        (inverseThreshold (2*C) d N))}

theorem threshold_mem_goodMass (C d : Nat) (hC : 0<C) {N : Nat}
    (hlegal : ActualRoleLegalIndex N)
    (hadv : (inverseThreshold C d N : ℝ) ≤ |advantage keyLaw H base encodePublic encodeCipher A N|) :
    N ∈ goodMassIndices keyLaw H base encodePublic encodeCipher A C d := by
  refine ⟨hlegal, ?_⟩
  exact Average.useful_mass_inverseThreshold (keyLaw N) (H N) (base N)
    (encodePublic N) (encodeCipher N) (A N) C d N hC hadv

/-- A literal one-bit nonuniform choice at each index; no per-key sign choice. -/
theorem orientedFresh_polynomial (hA : Adversary.Polynomial A) :
    ClassicalOracleBackend.PolynomialFamily (fun N => (A N).orientedFresh
      (sign keyLaw H base encodePublic encodeCipher A N)) :=
  Adversary.orientedFresh_polynomial A hA _

theorem absolute_ind_negligible_on_legal_indices
    (hfinite : ∀ C d : Nat, 0<C →
      (goodMassIndices keyLaw H base encodePublic encodeCipher A C d).Finite) :
    NegligibleOnProtectedRoles id (advantage keyLaw H base encodePublic encodeCipher A) := by
  intro exponent
  obtain ⟨cutoff, hcutoff⟩ := (hfinite 1 exponent (by decide)).bddAbove
  refine ⟨cutoff+1, ?_⟩
  intro N hlarge hprotected
  obtain ⟨M, hlegal, hMN⟩ := hprotected
  change M=N at hMN
  subst M
  have hnot : ¬ (inverseThreshold 1 exponent N : ℝ) ≤
      |advantage keyLaw H base encodePublic encodeCipher A N| := by
    intro hadv
    have hle := hcutoff (threshold_mem_goodMass keyLaw H base encodePublic encodeCipher A
      1 exponent (by decide) hlegal hadv)
    omega
  have hlt := lt_of_not_ge hnot
  have heq : (inverseThreshold 1 exponent N : ℝ) = 1/((N:ℝ)+1)^exponent := by
    simp [inverseThreshold]
  rw [heq] at hlt
  exact hlt.le

end NuSeal.EncodedINDClassical.Asymptotic

#print axioms NuSeal.EncodedINDClassical.Asymptotic.orientedFresh_polynomial
#print axioms NuSeal.EncodedINDClassical.Asymptotic.absolute_ind_negligible_on_legal_indices
