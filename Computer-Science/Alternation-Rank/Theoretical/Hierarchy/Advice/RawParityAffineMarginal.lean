import Theoretical.Hierarchy.Advice.RawParityAffine
import Theoretical.Hierarchy.Field.AffineSamples

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue BinaryIrreducible LocalArithmetization

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

theorem parity_point_query_fixed_length {h : Nat} (n : Nat) (modulus : Coefficients h)
    (u v : Fin n → Coefficients h) (i : Fin h) :
    (parityPointQuery n modulus u i).length = (parityPointQuery n modulus v i).length := by
  have hu := QueryTemplateTM.fill_length _ _ _
    (fill_raw_residue_template (parityTailWidth n) modulus i (parityConstraints n) (List.ofFn u))
  have hv := QueryTemplateTM.fill_length _ _ _
    (fill_raw_residue_template (parityTailWidth n) modulus i (parityConstraints n) (List.ofFn v))
  simp only [List.length_map, List.length_ofFn] at hu hv
  exact hu.trans hv.symm

/-- For any fixed query position, the sampled word has the same length
on every source and direction. The literal slots encode the only
dependence on the public field point. -/
theorem parity_affine_fixed_slot_length {h : Nat} (n : Nat) (modulus : Coefficients h)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Coefficients h) (x y : Transcript n)
    (d e : Fin n → Coefficients h) (slot : Fin ((degreeBound (parityConstraints n) + 1) * h)) :
    (parityAffineQueries n modulus nodes x d slot).length = (parityAffineQueries n modulus nodes y e slot).length := by
  unfold parityAffineQueries
  cases finProdFinEquiv.symm slot with
  | mk j i => exact parity_point_query_fixed_length n modulus _ _ i

private theorem affine_direction_equivalence {h n : Nat} (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (x : Transcript n) (node : Coefficients h) (hn : e node ≠ 0) :
    ∃ f : (Fin n → Coefficients h) ≃ (Fin n → Coefficients h),
      ∀ d, f d = affinePointCode modulus x node d := by
  let vector : (Fin n → Coefficients h) ≃ (Fin n → Residue modulus) := Equiv.piCongrRight (fun _ => e)
  let fieldLine := AffineSamples.linePoint (fun i => bit (x i)) (e node) hn
  refine ⟨vector.trans (fieldLine.trans vector.symm), fun d => vector.injective ?_⟩
  change vector (vector.symm (fieldLine (vector d))) = vector (affinePointCode modulus x node d)
  rw [Equiv.apply_symm_apply]
  funext i
  exact (affine_point_semantics modulus hh e he x node d i).symm

/-- Each bit-string query position has equal marginals on all source
words, even after an arbitrary fixed pointwise transformation and an
independent uniformly sampled tape. -/
theorem parity_affine_slot_marginal {h : Nat} {Tape Q : Type} [Fintype Tape] (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Coefficients h) (hn : ∀ j, e (nodes j) ≠ 0)
    (x y : Transcript n) (slot : Fin ((degreeBound (parityConstraints n) + 1) * h))
    (observe : List Bool → Tape → Q) (event : Q → Prop) :
    eventCount ((Fin n → Coefficients h) × Tape) (fun s => event (observe (parityAffineQueries n modulus nodes x s.1 slot) s.2)) =
      eventCount ((Fin n → Coefficients h) × Tape) (fun s => event (observe (parityAffineQueries n modulus nodes y s.1 slot) s.2)) := by
  let pair : Fin (degreeBound (parityConstraints n) + 1) × Fin h := finProdFinEquiv.symm slot
  let inspect (s : (Fin n → Coefficients h) × Tape) := event (observe (parityPointQuery n modulus s.1 pair.2) s.2)
  have same (z : Transcript n) :
      eventCount ((Fin n → Coefficients h) × Tape) (fun s => event (observe (parityAffineQueries n modulus nodes z s.1 slot) s.2)) =
        eventCount ((Fin n → Coefficients h) × Tape) inspect := by
    obtain ⟨f, hf⟩ := affine_direction_equivalence modulus hh e he z (nodes pair.1) (hn pair.1)
    let product := Equiv.prodCongr f (Equiv.refl Tape)
    have agrees (s : (Fin n → Coefficients h) × Tape) :
        parityAffineQueries n modulus nodes z s.1 slot = parityPointQuery n modulus (f s.1) pair.2 := by
      change parityPointQuery n modulus (affinePointCode modulus z (nodes pair.1) s.1) pair.2 = _
      rw [hf]
    let equivalence := product.subtypeEquiv (p := fun s => event (observe (parityAffineQueries n modulus nodes z s.1 slot) s.2))
      (q := inspect) (by intro s; rw [agrees]; rfl)
    rw [eventCount_card, eventCount_card]
    exact Nat.card_congr equivalence
  exact (same x).trans (same y).symm

end NPOracle.RawParityWitnessVerifierTM
