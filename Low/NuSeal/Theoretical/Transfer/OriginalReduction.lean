import Theoretical.Transfer.ReductionComposition
import Theoretical.Transfer.ExecutableVerifier

namespace NuSeal
open FiniteRealLaw RingEncoding

/-- The original strict minimum width is large enough for the original
two source blocks and their prescribed zero filler. -/
theorem generated_source_width_gt_twice_k (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    2 * p.k < p.width := by
  let p := generatedSourceParameters N hN
  have h := generatedSourceParameters_conditions N hN
  have hN2 : 256 ≤ N ^ 2 := by nlinarith
  have hn : 16 ≤ p.n := by
    change 16 ≤ 512 * N ^ 2
    omega
  have hq : 2 ^ 12 < p.q := by
    have hqlo : 16 * p.n ^ 2 < p.q := h.2.2.1
    norm_num
    nlinarith
  have hk : 0 < p.k := by
    change 0 < 2 * N ^ 2
    omega
  have hs : 0 < p.crtCount := Nat.div_pos h.2.1 h.1
  exact sourceWidth_gt_twice_k p.k p.f p.q p.crtCount p.precision hk h.1 hs hq

theorem original_padding_dimension (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    N ^ 2 + (N ^ 2 + (p.width - 2 * N ^ 2)) = p.width := by
  have hw := generated_source_width_gt_twice_k N hN
  change 2 * (2 * N ^ 2) < (generatedSourceParameters N hN).width at hw
  dsimp only
  omega

/-- The final original-source check always reconstructs `(F*y,y,0)` and checks
the original modulus and radius. It does not substitute the compiler's radius. -/
def finalSourceCheck (p : SourceParameters) {d r t z : Nat}
    (S : Fin t → Fin r → Int) (y : Fin r → Fin d → Int) : Bool :=
  verifyCoefficientOriginal p.q p.radius p.scale S
    (fun i k => (p.scale : Int) * y i k) y (fun _ : Fin z => fun _ => 0)

theorem finalSourceCheck_complete (p : SourceParameters) {d r t z : Nat}
    (S : Fin t → Fin r → Int) (y : Fin r → Fin d → Int)
    (hy : CoefficientCoreRelation p.radius p.scale S y) :
    finalSourceCheck (z := z) p S y = true :=
  verifyCoefficientOriginal_complete _ _ _ _ _ hy

/-- The Boolean output test is exactly the original quotient-ring matrix and
full integer-norm test for the canonical reconstructed witness. -/
theorem finalSourceCheck_iff_matrix (p : SourceParameters) [Fact (1 < p.q)]
    {d r t z : Nat} (hd : 0 < d) (S : Fin t → Fin r → Int)
    (y : Fin r → Fin d → Int) :
    finalSourceCheck (z := z) p S y = true ↔
      MatrixOriginalRelation (q := p.q) hd p.radius p.scale S
        (fun i k => (p.scale : Int) * y i k) y (fun _ : Fin z => fun _ => 0) :=
  verifyCoefficientOriginal_iff_ring _ _ _ _ _ _ _

theorem generated_finalSourceCheck_sound (N : Nat) (hN : 16 ≤ N)
    {d r t z : Nat} (S : Fin t → Fin r → Int) (y : Fin r → Fin d → Int)
    (hr : r ≤ 512 * N ^ 2) (hS : BinaryMatrix S)
    (hcheck : finalSourceCheck (z := z) (generatedSourceParameters N hN) S y = true) :
    let p := generatedSourceParameters N hN
    CoefficientCoreRelation p.radius p.scale S y := by
  apply (generated_source_verifier_core_equivalence (z := z) N hN S y hr hS).mp
  exact ⟨_, _, hcheck⟩

/-- Explicit finite conditional composition specialized to the genuine source
generator and the implemented final source check. The whole output law is
still a parameter: concrete compiler/crypto/sampling/resource instantiations
remain obligations and are not replaced by a target-security axiom. -/
theorem finite_original_source_recovery
    {Pub Desc Out Slice : Type*}
    [Fintype Pub] [Fintype Desc] [Fintype Out] [Fintype Slice]
    (N : Nat) (hN : 16 ≤ N)
    (S : Fin (N ^ 2) → Fin (N ^ 2) → Int)
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (run : Pub × Desc → FiniteRealLaw Out)
    (good : Pub × Desc → Prop) (test : Out → Bool)
    (sim : FiniteRealLaw Out) (sliceLaw : FiniteRealLaw Slice)
    (isolated : Slice → Prop) (source : Slice → FiniteRealLaw Out)
    (decode : Slice → Out → Fin (N ^ 2) → Fin 256 → Int)
    (nuE deltaSim deltaSource epsilon0 L : ℝ) (R : Nat)
    (hgood : ∀ context, good context →
      1 - nuE ≤ (run context).prob (fun out => test out = true))
    (hsim : |((freshContext keyLaw H).joint run).prob
      (fun contextOut => test contextOut.2 = true) - sim.prob (fun out => test out = true)|
      ≤ deltaSim)
    (hsource : ∀ s, isolated s →
      |sim.prob (fun out => test out = true) -
        (source s).prob (fun out => test out = true)| ≤ deltaSource)
    (hreconstruct : ∀ s, isolated s → ∀ out, 0 < (source s).weight out →
      test out = true → CoefficientCoreRelation
        (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale
        S (decode s out))
    (heps : 0 < epsilon0) (hmass : epsilon0 ≤ (freshContext keyLaw H).prob good)
    (hnu : nuE ≤ 1 / 4) (hloss : deltaSim + deltaSource ≤ epsilon0 / 4)
    (hL : 0 < L) (hiso : 3 / (16 * L) ≤ sliceLaw.prob isolated)
    (hR : 16 * L / epsilon0 ≤ (R : ℝ)) :
    2 / 3 < ((sliceLaw.joint source).iid R).prob (fun trials =>
      ∃ i, finalSourceCheck (z := (generatedSourceParameters N hN).width - 2 * N ^ 2)
        (generatedSourceParameters N hN) S
        (decode (trials i).1 (trials i).2) = true) := by
  apply finite_conditional_reduction keyLaw H run good test sim sliceLaw isolated
    source decode (finalSourceCheck
      (z := (generatedSourceParameters N hN).width - 2 * N ^ 2)
      (generatedSourceParameters N hN) S)
    nuE deltaSim deltaSource epsilon0 L R hgood hsim hsource
  · intro s hs out hsupport htest
    exact finalSourceCheck_complete _ _ _ (hreconstruct s hs out hsupport htest)
  · exact heps
  · exact hmass
  · exact hnu
  · exact hloss
  · exact hL
  · exact hiso
  · exact hR

end NuSeal
