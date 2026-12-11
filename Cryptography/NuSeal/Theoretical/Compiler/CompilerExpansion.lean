import Theoretical.Compiler.CompilerRawTape

/-!
# Genuine all-coefficient scalar expansion of arbitrary quotient-ring matrices

The entry at `(i,k),(j,l)` is coefficient `k` of `A[i,j] * X^l` in the actual
negacyclic quotient. Thus arbitrary nonconstant filler entries are expanded,
not treated as constants or replaced by a postulated ring/vector interface.
The resulting scalar modular equations keep the same unreduced integer norm.
-/
namespace NuSeal.CompilerExpansion

open scoped BigOperators
open RingEncoding CompilerMixing

section General

variable {q d : Nat} [Fact (1 < q)]

/-- Matrix of the full coefficient action, including negacyclic cross-degree mixing. -/
noncomputable def scalarMatrix {I J : Type*} (hd : 0 < d) (A : Matrix I J (Rq q d)) :
    Matrix (I × Fin d) (J × Fin d) (ZMod q) :=
  fun ik jl => coeffEquiv hd (A ik.1 jl.1 * AdjoinRoot.root (modulus q d) ^ jl.2.val) ik.2

/-- All target coefficients in the quotient's proved power basis. -/
noncomputable def scalarTarget {I : Type*} (hd : 0 < d) (t : I → Rq q d) :
    I × Fin d → ZMod q := fun ik => coeffEquiv hd (t ik.1) ik.2

/-- Flatten original integer coefficients, reducing each one only for evaluation. -/
def reducedVector {J : Type*} (z : J → Fin d → Int) : J × Fin d → ZMod q :=
  fun jl => (z jl.1 jl.2 : ZMod q)

theorem coefficient_int_mul (hd : 0 < d) (c : Int) (a : Rq q d) (k : Fin d) :
    coeffEquiv hd ((c : Rq q d) * a) k = (c : ZMod q) * coeffEquiv hd a k := by
  have hs : (c : Rq q d) * a = (c : ZMod q) • a := by
    simp [Algebra.smul_def]
  rw [hs, LinearEquiv.map_smul]
  rfl

/-- Multiplication by an arbitrary ring element has precisely the displayed
coefficient convolution, as derived from the actual power-basis encoding. -/
theorem coefficient_mul_encode (hd : 0 < d) (a : Rq q d) (v : Fin d → Int) (k : Fin d) :
    coeffEquiv hd (a * encode hd v) k =
      ∑ l, coeffEquiv hd (a * AdjoinRoot.root (modulus q d) ^ l.val) k * (v l : ZMod q) := by
  rw [encode_eq_sum, Finset.mul_sum, map_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  have he : a * ((v l : Rq q d) * AdjoinRoot.root (modulus q d) ^ l.val) =
      (v l : Rq q d) * (a * AdjoinRoot.root (modulus q d) ^ l.val) := by ring
  rw [he, coefficient_int_mul, mul_comm]

/-- Actual matrix multiplication and full coefficient expansion commute. -/
theorem scalarMatrix_mulVec {I J : Type*} [Fintype J] (hd : 0 < d)
    (A : Matrix I J (Rq q d)) (z : J → Fin d → Int) :
    (scalarMatrix hd A).mulVec (reducedVector z) =
      scalarTarget hd (A.mulVec (fun j => encode hd (z j))) := by
  funext ik
  rcases ik with ⟨i, k⟩
  simp only [Matrix.mulVec, dotProduct, scalarMatrix, reducedVector, scalarTarget,
    Fintype.sum_prod_type, map_sum, Finset.sum_apply, coefficient_mul_encode]

/-- Coefficient equality is equivalent to ring equality, including all degrees. -/
theorem scalarTarget_eq_iff {I : Type*} (hd : 0 < d) (s t : I → Rq q d) :
    scalarTarget hd s = scalarTarget hd t ↔ s = t := by
  constructor
  · intro h
    funext i
    apply (coeffEquiv hd).injective
    funext k
    exact congrFun h (i, k)
  · intro h
    rw [h]

/-- The exact scalar modular matrix equation for an arbitrary quotient matrix. -/
theorem scalar_equation_iff {I J : Type*} [Fintype J] (hd : 0 < d)
    (A : Matrix I J (Rq q d)) (t : I → Rq q d) (z : J → Fin d → Int) :
    (scalarMatrix hd A).mulVec (reducedVector z) = scalarTarget hd t ↔
      A.mulVec (fun j => encode hd (z j)) = t := by
  rw [scalarMatrix_mulVec, scalarTarget_eq_iff]

/-- Canonical nonnegative integer representatives of every expanded entry. -/
noncomputable def integerMatrix {I J : Type*} (hd : 0 < d) (A : Matrix I J (Rq q d)) :
    Matrix (I × Fin d) (J × Fin d) Int :=
  fun ik jl => ((scalarMatrix hd A ik jl).val : Int)

noncomputable def integerTarget {I : Type*} (hd : 0 < d) (t : I → Rq q d) :
    I × Fin d → Int := fun ik => ((scalarTarget hd t ik).val : Int)

/-- Flattening retains the actual signed integer coefficients, with no reduction. -/
def integerVector {J : Type*} (z : J → Fin d → Int) : J × Fin d → Int :=
  fun jl => z jl.1 jl.2

theorem canonical_integer_cast (a : ZMod q) : ((a.val : Int) : ZMod q) = a := by
  have hq : 1 < q := Fact.out
  let : NeZero q := ⟨by omega⟩
  simp

theorem integerMatrix_cast {I J : Type*} (hd : 0 < d) (A : Matrix I J (Rq q d))
    (ik : I × Fin d) (jl : J × Fin d) :
    (integerMatrix hd A ik jl : ZMod q) = scalarMatrix hd A ik jl :=
  canonical_integer_cast _

theorem integerTarget_cast {I : Type*} (hd : 0 < d) (t : I → Rq q d) (ik : I × Fin d) :
    (integerTarget hd t ik : ZMod q) = scalarTarget hd t ik :=
  canonical_integer_cast _

theorem integerMatrix_mulVec_cast {I J : Type*} [Fintype J] (hd : 0 < d)
    (A : Matrix I J (Rq q d)) (z : J → Fin d → Int) (ik : I × Fin d) :
    ((integerMatrix hd A).mulVec (integerVector z) ik : ZMod q) =
      (scalarMatrix hd A).mulVec (reducedVector z) ik := by
  simp [Matrix.mulVec, dotProduct, integerMatrix_cast, integerVector, reducedVector]

/-- Scalar equations expressed solely as integer congruences using canonical
representatives, equivalent to the original ring equation for every answer. -/
theorem integer_equation_iff {I J : Type*} [Fintype J] (hd : 0 < d)
    (A : Matrix I J (Rq q d)) (t : I → Rq q d) (z : J → Fin d → Int) :
    (∀ ik, Int.ModEq (q : Int) ((integerMatrix hd A).mulVec (integerVector z) ik)
      (integerTarget hd t ik)) ↔ A.mulVec (fun j => encode hd (z j)) = t := by
  constructor
  · intro h
    apply (scalar_equation_iff hd A t z).mp
    funext ik
    have hi := (ZMod.intCast_eq_intCast_iff
      ((integerMatrix hd A).mulVec (integerVector z) ik) (integerTarget hd t ik) q).mpr (h ik)
    simpa only [integerMatrix_mulVec_cast, integerTarget_cast] using hi
  · intro h ik
    apply (ZMod.intCast_eq_intCast_iff
      ((integerMatrix hd A).mulVec (integerVector z) ik) (integerTarget hd t ik) q).mp
    rw [integerMatrix_mulVec_cast, integerTarget_cast]
    exact congrFun ((scalar_equation_iff hd A t z).mpr h) ik

theorem integerVector_normSq {J : Type*} [Fintype J] (z : J → Fin d → Int) :
    (∑ jl, integerVector z jl ^ 2) = coefficientNormSq z := by
  simp [integerVector, coefficientNormSq, Fintype.sum_prod_type]

/-- Full Euclidean short-preimage relation for the expanded integer matrix. -/
def ScalarShortRelation {I J : Type*} [Fintype J] (hd : 0 < d)
    (B : Int) (A : Matrix I J (Rq q d)) (t : I → Rq q d) (z : J → Fin d → Int) : Prop :=
  (∀ ik, Int.ModEq (q : Int) ((integerMatrix hd A).mulVec (integerVector z) ik)
    (integerTarget hd t ik)) ∧ (∑ jl, integerVector z jl ^ 2) ≤ B ^ 2

theorem scalar_short_iff {I J : Type*} [Fintype J] (hd : 0 < d)
    (B : Int) (A : Matrix I J (Rq q d)) (t : I → Rq q d) (z : J → Fin d → Int) :
    ScalarShortRelation hd B A t z ↔ EncodedShortRelation hd B A t z := by
  rw [ScalarShortRelation, integer_equation_iff, integerVector_normSq]
  rfl

end General

/-- Reshape a flat integer vector without changing or reducing its entries. -/
def unflattenVector {J : Type*} {d : Nat} (v : J × Fin d → Int) : J → Fin d → Int :=
  fun j k => v (j, k)

@[simp] theorem unflatten_integerVector {J : Type*} {d : Nat} (z : J → Fin d → Int) :
    unflattenVector (integerVector z) = z := rfl

@[simp] theorem integerVector_unflatten {J : Type*} {d : Nat} (v : J × Fin d → Int) :
    integerVector (unflattenVector v) = v := rfl

end NuSeal.CompilerExpansion

namespace NuSeal.Compiler

open scoped BigOperators
open RingEncoding CompilerMixing CompilerExpansion

abbrev PinnedProgram.ScalarAnswer {n m : Nat} (p : PinnedProgram n m) (N : Nat) :=
  p.GeneratedColumn N × Fin 256 → Int

/-- The final scalar integer matrix G, including every coefficient of nonconstant
Z, the actual parsed row tape, and the actual tag/sign column transformation. -/
noncomputable def PinnedProgram.RawScalarMatrix {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    Matrix (p.GeneratedRow N × Fin 256) (p.GeneratedColumn N × Fin 256) Int :=
  integerMatrix (by decide) (p.RawMatrix N bits)

noncomputable def PinnedProgram.RawScalarTarget {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    p.GeneratedRow N × Fin 256 → Int :=
  integerTarget (by decide) (p.RawTarget N bits)

/-- Ordinary scalar modular short-preimage relation, with the unreduced integer
sum of squares across every scalar answer coordinate. -/
def PinnedProgram.RawScalarComp {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (v : p.ScalarAnswer N) : Prop :=
  (∀ ik, Int.ModEq ((p.compilerParameters N).q : Int)
    ((p.RawScalarMatrix N bits).mulVec v ik) (p.RawScalarTarget N bits ik)) ∧
  (∑ jl, v jl ^ 2) ≤ ((p.compilerParameters N).radius : Int) ^ 2

noncomputable def PinnedProgram.RawScalarFwd {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (x : Fin n → Bool) : p.ScalarAnswer N :=
  integerVector (p.RawFwd N bits x)

noncomputable def PinnedProgram.RawScalarExt {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (v : p.ScalarAnswer N) : Fin n → Bool :=
  p.RawExt N bits (unflattenVector v)

theorem PinnedProgram.raw_scalar_iff_ring {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (v : p.ScalarAnswer N) :
    p.RawScalarComp N bits v ↔ p.RawComp N bits (unflattenVector v) := by
  exact scalar_short_iff (by decide) (p.compilerParameters N).radius
    (p.RawMatrix N bits) (p.RawTarget N bits) (unflattenVector v)

/-- Fully expanded scalar Fwd correctness on every public bit tape. -/
theorem PinnedProgram.RawScalarFwd_complete {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool)
    (x : Fin n → Bool) (hx : p.Accepts x) :
    p.RawScalarComp N bits (p.RawScalarFwd N bits x) := by
  apply (p.raw_scalar_iff_ring N bits _).mpr
  exact p.RawFwd_complete N bits x hx

/-- Every short integer scalar solution of Gv=t mod q yields an accepting graph
input, including answers unrelated to Fwd and tapes with tag collisions. -/
theorem PinnedProgram.raw_scalar_every_answer_Ext {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool)
    (v : p.ScalarAnswer N) (hv : p.RawScalarComp N bits v) :
    p.Accepts (p.RawScalarExt N bits v) :=
  p.raw_every_answer_Ext N bits (unflattenVector v) ((p.raw_scalar_iff_ring N bits v).mp hv)

theorem PinnedProgram.RawScalarExt_RawScalarFwd {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (x : Fin n → Bool) :
    p.RawScalarExt N bits (p.RawScalarFwd N bits x) = x :=
  p.RawExt_RawFwd N bits x

/-- The final original scalar-matrix statement with all generator, padding,
mixing, coefficient expansion, and norm-fill obligations discharged. -/
theorem PinnedProgram.raw_scalar_equation_iff_accepts {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    (∃ v : p.ScalarAnswer N,
      (∀ ik, Int.ModEq ((p.compilerParameters N).q : Int)
        ((p.RawScalarMatrix N bits).mulVec v ik) (p.RawScalarTarget N bits ik)) ∧
      (∑ jl, v jl ^ 2) ≤ ((p.compilerParameters N).radius : Int) ^ 2) ↔
      ∃ x, p.Accepts x := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨p.RawScalarExt N bits v, p.raw_scalar_every_answer_Ext N bits v hv⟩
  · rintro ⟨x, hx⟩
    exact ⟨p.RawScalarFwd N bits x, p.RawScalarFwd_complete N bits x hx⟩

/-- Scalar expansion has exactly the original n_M rows and k_Q columns. -/
theorem PinnedProgram.raw_scalar_dimensions {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) :
    Fintype.card (p.GeneratedRow N × Fin 256) = (p.compilerParameters N).n ∧
    Fintype.card (p.GeneratedColumn N × Fin 256) = (p.compilerParameters N).coefficientCount := by
  constructor
  · rw [Fintype.card_prod, p.generated_row_card, Fintype.card_fin]
    exact (Nat.mul_comm _ _).trans (parameter_dimension_identity (p.compilerParameters N)).symm
  · exact p.generated_coefficient_card N

end NuSeal.Compiler
