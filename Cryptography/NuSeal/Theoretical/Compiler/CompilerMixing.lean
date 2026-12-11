import Theoretical.Transfer.RingEncoding
import MathlibImports

/-!
# Concrete public compiler mixing from original iOroute §4.2

The maps in this file implement the signed module-column permutation and the
chronological row additions in the original compiler. Each inverse is given by
an explicit formula and proved correct. Row coefficients are arbitrary ring
elements: no nonzero or unit hypothesis is used. Integer norms are taken in all
fixed-basis coefficients, before reduction modulo the ring modulus.
-/

namespace NuSeal.CompilerMixing

open scoped BigOperators

/-- A tape bit acts as a sign, with `true` selecting negation. -/
def signAction {M : Type*} [Neg M] (b : Bool) (x : M) : M :=
  if b then -x else x

@[simp] theorem signAction_involutive {M : Type*} [InvolutiveNeg M]
    (b : Bool) (x : M) : signAction b (signAction b x) = x := by
  cases b <;> simp [signAction]

@[simp] theorem signAction_zero {M : Type*} [NegZeroClass M] (b : Bool) :
    signAction b (0 : M) = 0 := by
  cases b <;> simp [signAction]

theorem signAction_add {M : Type*} [AddCommGroup M] (b : Bool) (x y : M) :
    signAction b (x + y) = signAction b x + signAction b y := by
  cases b <;> simp [signAction, add_comm]

theorem signAction_mul_signAction {R : Type*} [Ring R] (b : Bool) (x y : R) :
    signAction b x * signAction b y = x * y := by
  cases b <;> simp [signAction]

theorem signAction_square (b : Bool) (x : Int) : (signAction b x) ^ 2 = x ^ 2 := by
  cases b <;> simp [signAction]

/-- `z_j = sigma_j a_{pi(j)}`, using signs indexed by sorted column position. -/
def signedPermute {I M : Type*} [Neg M] (pi : Equiv.Perm I) (signs : I → Bool)
    (v : I → M) : I → M := fun j => signAction (signs j) (v (pi j))

/-- Restore original columns by inverse permutation and the matching sign bit. -/
def signedUnpermute {I M : Type*} [Neg M] (pi : Equiv.Perm I) (signs : I → Bool)
    (v : I → M) : I → M :=
  fun i => signAction (signs (pi.symm i)) (v (pi.symm i))

@[simp] theorem signedUnpermute_signedPermute {I M : Type*} [InvolutiveNeg M]
    (pi : Equiv.Perm I) (signs : I → Bool) (v : I → M) :
    signedUnpermute pi signs (signedPermute pi signs v) = v := by
  funext i
  simp [signedUnpermute, signedPermute]

@[simp] theorem signedPermute_signedUnpermute {I M : Type*} [InvolutiveNeg M]
    (pi : Equiv.Perm I) (signs : I → Bool) (v : I → M) :
    signedPermute pi signs (signedUnpermute pi signs v) = v := by
  funext i
  simp [signedUnpermute, signedPermute]

/-- A constructed equivalence, with no assumed inverse law. -/
def signedPermutationEquiv {I M : Type*} [InvolutiveNeg M]
    (pi : Equiv.Perm I) (signs : I → Bool) : (I → M) ≃ (I → M) where
  toFun := signedPermute pi signs
  invFun := signedUnpermute pi signs
  left_inv := signedUnpermute_signedPermute pi signs
  right_inv := signedPermute_signedUnpermute pi signs

/-- Squared norm of every integer coefficient of a finite module vector. -/
def coefficientNormSq {I D : Type*} [Fintype I] [Fintype D]
    (v : I → D → Int) : Int := ∑ i, ∑ k, v i k ^ 2

theorem coefficientNormSq_nonneg {I D : Type*} [Fintype I] [Fintype D]
    (v : I → D → Int) : 0 ≤ coefficientNormSq v := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg (v i k)

theorem signedPermute_coefficientNormSq {I D : Type*} [Fintype I] [Fintype D]
    (pi : Equiv.Perm I) (signs : I → Bool) (v : I → D → Int) :
    coefficientNormSq (signedPermute pi signs v) = coefficientNormSq v := by
  unfold coefficientNormSq signedPermute
  have h : ∀ j k, (signAction (signs j) (v (pi j)) k) ^ 2 = v (pi j) k ^ 2 := by
    intro j k
    cases signs j <;> simp [signAction]
  simp_rw [h]
  exact Equiv.sum_comp pi (fun i => ∑ k, v i k ^ 2)

theorem signedUnpermute_coefficientNormSq {I D : Type*} [Fintype I] [Fintype D]
    (pi : Equiv.Perm I) (signs : I → Bool) (v : I → D → Int) :
    coefficientNormSq (signedUnpermute pi signs v) = coefficientNormSq v := by
  exact signedPermute_coefficientNormSq pi.symm (fun i => signs (pi.symm i)) v

theorem signedPermute_vectorNormSq {r d : Nat} (pi : Equiv.Perm (Fin r))
    (signs : Fin r → Bool) (v : Fin r → Fin d → Int) :
    RingEncoding.vectorNormSq (signedPermute pi signs v) = RingEncoding.vectorNormSq v :=
  signedPermute_coefficientNormSq pi signs v

theorem signedUnpermute_vectorNormSq {r d : Nat} (pi : Equiv.Perm (Fin r))
    (signs : Fin r → Bool) (v : Fin r → Fin d → Int) :
    RingEncoding.vectorNormSq (signedUnpermute pi signs v) = RingEncoding.vectorNormSq v :=
  signedUnpermute_coefficientNormSq pi signs v

theorem signAction_sub {M : Type*} [AddCommGroup M] (b : Bool) (x y : M) :
    signAction b (x - y) = signAction b x - signAction b y := by
  cases b <;> simp [signAction, sub_eq_add_neg, add_comm]

theorem signedPermute_sub {I M : Type*} [AddCommGroup M]
    (pi : Equiv.Perm I) (signs : I → Bool) (v w : I → M) :
    signedPermute pi signs (v - w) = signedPermute pi signs v - signedPermute pi signs w := by
  funext i
  exact signAction_sub (signs i) (v (pi i)) (w (pi i))

/-- Squared distances, as well as norms, are exactly preserved. -/
theorem signedPermute_distanceSq {I D : Type*} [Fintype I] [Fintype D]
    (pi : Equiv.Perm I) (signs : I → Bool) (v w : I → D → Int) :
    coefficientNormSq (signedPermute pi signs v - signedPermute pi signs w) =
      coefficientNormSq (v - w) := by
  rw [← signedPermute_sub, signedPermute_coefficientNormSq]

/-- Concrete right multiplication by the signed column-permutation matrix. -/
def signedColumns {I J R : Type*} [Neg R] (pi : Equiv.Perm J) (signs : J → Bool)
    (A : Matrix I J R) : Matrix I J R :=
  fun i j => signAction (signs j) (A i (pi j))

theorem signedColumns_mulVec_signedPermute {I J R : Type*} [Fintype J] [Ring R]
    (pi : Equiv.Perm J) (signs : J → Bool) (A : Matrix I J R) (x : J → R) :
    (signedColumns pi signs A).mulVec (signedPermute pi signs x) = A.mulVec x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, signedColumns, signedPermute,
    signAction_mul_signAction]
  exact Equiv.sum_comp pi (fun j => A i j * x j)

theorem signedColumns_mulVec {I J R : Type*} [Fintype J] [Ring R]
    (pi : Equiv.Perm J) (signs : J → Bool) (A : Matrix I J R) (z : J → R) :
    (signedColumns pi signs A).mulVec z = A.mulVec (signedUnpermute pi signs z) := by
  simpa using signedColumns_mulVec_signedPermute pi signs A (signedUnpermute pi signs z)

theorem signedColumns_equation_iff {I J R : Type*} [Fintype J] [Ring R]
    (pi : Equiv.Perm J) (signs : J → Bool) (A : Matrix I J R) (z : J → R)
    (u : I → R) :
    (signedColumns pi signs A).mulVec z = u ↔
      A.mulVec (signedUnpermute pi signs z) = u := by
  rw [signedColumns_mulVec]

section RowShears

variable {R I M : Type*} [Ring R] [DecidableEq I] [AddCommGroup M] [Module R M]

/-- Replace row `target` by itself plus `c` times the current `source` row. -/
def rowShear (target source : I) (c : R) (v : I → M) : I → M :=
  fun i => if i = target then v target + c • v source else v i

@[simp] theorem rowShear_target (target source : I) (c : R) (v : I → M) :
    rowShear target source c v target = v target + c • v source := by
  simp [rowShear]

theorem rowShear_other (target source : I) (c : R) (v : I → M) (i : I)
    (hi : i ≠ target) : rowShear target source c v i = v i := by
  simp [rowShear, hi]

/-- Negating the coefficient undoes a shear; `c` need not be a unit. -/
@[simp] theorem rowShear_neg_rowShear (target source : I) (c : R) (v : I → M)
    (hne : source ≠ target) :
    rowShear target source (-c) (rowShear target source c v) = v := by
  funext i
  by_cases hi : i = target
  · subst i
    simp [rowShear, hne, neg_smul]
  · simp [rowShear, hi]

@[simp] theorem rowShear_rowShear_neg (target source : I) (c : R) (v : I → M)
    (hne : source ≠ target) :
    rowShear target source c (rowShear target source (-c) v) = v := by
  simpa using rowShear_neg_rowShear target source (-c) v hne

/-- Concrete row shear as an equivalence, over an arbitrary coefficient ring. -/
def rowShearEquiv (target source : I) (c : R) (hne : source ≠ target) :
    (I → M) ≃ (I → M) where
  toFun := rowShear target source c
  invFun := rowShear target source (-c)
  left_inv := fun v => rowShear_neg_rowShear target source c v hne
  right_inv := fun v => rowShear_rowShear_neg target source c v hne

theorem rowShear_eq_iff (target source : I) (c : R) (hne : source ≠ target)
    (v w : I → M) : rowShear target source c v = rowShear target source c w ↔ v = w :=
  (rowShearEquiv target source c hne).injective.eq_iff

end RowShears

/-- A tape entry records the two distinct rows and its arbitrary ring scalar. -/
structure RowShearStep (R I : Type*) where
  target : I
  source : I
  coeff : R
  distinct : source ≠ target

/-- Chronological application: the head entry is applied first. -/
def applyRowShears {R I M : Type*} [Ring R] [DecidableEq I]
    [AddCommGroup M] [Module R M] : List (RowShearStep R I) → (I → M) → (I → M)
  | [], v => v
  | s :: ss, v => applyRowShears ss (rowShear s.target s.source s.coeff v)

/-- Undo tape entries in reverse order, negating every coefficient. -/
def undoRowShears {R I M : Type*} [Ring R] [DecidableEq I]
    [AddCommGroup M] [Module R M] : List (RowShearStep R I) → (I → M) → (I → M)
  | [], v => v
  | s :: ss, v => rowShear s.target s.source (-s.coeff) (undoRowShears ss v)

@[simp] theorem undoRowShears_applyRowShears {R I M : Type*} [Ring R] [DecidableEq I]
    [AddCommGroup M] [Module R M] (steps : List (RowShearStep R I)) (v : I → M) :
    undoRowShears steps (applyRowShears steps v) = v := by
  induction steps generalizing v with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyRowShears, undoRowShears, ih]
    exact rowShear_neg_rowShear s.target s.source s.coeff v s.distinct

@[simp] theorem applyRowShears_undoRowShears {R I M : Type*} [Ring R] [DecidableEq I]
    [AddCommGroup M] [Module R M] (steps : List (RowShearStep R I)) (v : I → M) :
    applyRowShears steps (undoRowShears steps v) = v := by
  induction steps generalizing v with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyRowShears, undoRowShears,
      rowShear_rowShear_neg s.target s.source s.coeff _ s.distinct, ih]

/-- Constructed equivalence for an entire finite public tape. -/
def rowShearsEquiv {R I M : Type*} [Ring R] [DecidableEq I]
    [AddCommGroup M] [Module R M] (steps : List (RowShearStep R I)) :
    (I → M) ≃ (I → M) where
  toFun := applyRowShears steps
  invFun := undoRowShears steps
  left_inv := undoRowShears_applyRowShears steps
  right_inv := applyRowShears_undoRowShears steps

theorem applyRowShears_eq_iff {R I M : Type*} [Ring R] [DecidableEq I]
    [AddCommGroup M] [Module R M] (steps : List (RowShearStep R I)) (v w : I → M) :
    applyRowShears steps v = applyRowShears steps w ↔ v = w :=
  (rowShearsEquiv steps).injective.eq_iff

theorem applyRowShears_append {R I M : Type*} [Ring R] [DecidableEq I]
    [AddCommGroup M] [Module R M] (first second : List (RowShearStep R I))
    (v : I → M) :
    applyRowShears (first ++ second) v = applyRowShears second (applyRowShears first v) := by
  induction first generalizing v with
  | nil => rfl
  | cons s ss ih => exact ih _

/-- Row mixing commutes with matrix evaluation, so targets can be mixed in sync. -/
theorem rowShear_mulVec {R I J : Type*} [Ring R] [DecidableEq I] [Fintype J]
    (target source : I) (c : R) (A : Matrix I J R) (x : J → R) :
    Matrix.mulVec (rowShear target source c A) x = rowShear target source c (A.mulVec x) := by
  funext i
  by_cases hi : i = target
  · subst i
    simp [rowShear, Matrix.mulVec, dotProduct, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  · simp [rowShear, Matrix.mulVec, dotProduct, hi]

theorem rowShear_equation_iff {R I J : Type*} [Ring R] [DecidableEq I] [Fintype J]
    (target source : I) (c : R) (hne : source ≠ target) (A : Matrix I J R)
    (x : J → R) (u : I → R) :
    Matrix.mulVec (rowShear target source c A) x = rowShear target source c u ↔ A.mulVec x = u := by
  rw [rowShear_mulVec, rowShear_eq_iff target source c hne]

set_option backward.isDefEq.respectTransparency false in
theorem applyRowShears_mulVec {R I J : Type*} [Ring R] [DecidableEq I] [Fintype J]
    (steps : List (RowShearStep R I)) (A : Matrix I J R) (x : J → R) :
    Matrix.mulVec (applyRowShears steps A) x = applyRowShears steps (A.mulVec x) := by
  induction steps generalizing A with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyRowShears, ih, rowShear_mulVec]

theorem applyRowShears_equation_iff {R I J : Type*} [Ring R] [DecidableEq I] [Fintype J]
    (steps : List (RowShearStep R I)) (A : Matrix I J R) (x : J → R) (u : I → R) :
    Matrix.mulVec (applyRowShears steps A) x = applyRowShears steps u ↔ A.mulVec x = u := by
  rw [applyRowShears_mulVec, applyRowShears_eq_iff]

/-- The actual mixed matrix `P_row A J_col`, expressed without opaque matrices. -/
def mixedMatrix {R I J : Type*} [Ring R] [DecidableEq I]
    (steps : List (RowShearStep R I)) (pi : Equiv.Perm J) (signs : J → Bool)
    (A : Matrix I J R) : Matrix I J R :=
  signedColumns pi signs (applyRowShears steps A)

set_option backward.isDefEq.respectTransparency false in
/-- Every mixed answer, not merely a forward-generated answer, transports back. -/
theorem mixedMatrix_equation_iff {R I J : Type*} [Ring R] [DecidableEq I] [Fintype J]
    (steps : List (RowShearStep R I)) (pi : Equiv.Perm J) (signs : J → Bool)
    (A : Matrix I J R) (u : I → R) (z : J → R) :
    (mixedMatrix steps pi signs A).mulVec z = applyRowShears steps u ↔
      A.mulVec (signedUnpermute pi signs z) = u := by
  rw [mixedMatrix, signedColumns_mulVec, applyRowShears_equation_iff]

/-- Forward correctness for the concrete public row and column maps. -/
theorem mixedMatrix_forward {R I J : Type*} [Ring R] [DecidableEq I] [Fintype J]
    (steps : List (RowShearStep R I)) (pi : Equiv.Perm J) (signs : J → Bool)
    (A : Matrix I J R) (u : I → R) (a : J → R) (ha : A.mulVec a = u) :
    (mixedMatrix steps pi signs A).mulVec (signedPermute pi signs a) =
      applyRowShears steps u := by
  rw [mixedMatrix_equation_iff, signedUnpermute_signedPermute]
  exact ha

/-- Explicit signed permutation matrix, with column `j` equal to
`sigma_j e_(pi j)`, exactly as in the original compiler. -/
def signedColumnMatrix {J R : Type*} [DecidableEq J] [Ring R]
    (pi : Equiv.Perm J) (signs : J → Bool) : Matrix J J R :=
  fun i j => if i = pi j then signAction (signs j) 1 else 0

theorem mul_signedColumnMatrix {I J R : Type*} [DecidableEq J] [Fintype J] [Ring R]
    (pi : Equiv.Perm J) (signs : J → Bool) (A : Matrix I J R) :
    A * signedColumnMatrix pi signs = signedColumns pi signs A := by
  funext i j
  simp only [Matrix.mul_apply, signedColumnMatrix, signedColumns, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases signs j <;> simp [signAction]

theorem signedColumnMatrix_mulVec {J R : Type*} [DecidableEq J] [Fintype J] [Ring R]
    (pi : Equiv.Perm J) (signs : J → Bool) (z : J → R) :
    (signedColumnMatrix pi signs : Matrix J J R).mulVec z = signedUnpermute pi signs z := by
  have h := signedColumns_mulVec pi signs (1 : Matrix J J R) z
  rw [← mul_signedColumnMatrix, Matrix.one_mul, Matrix.one_mulVec] at h
  exact h

/-- Mixing the identity constructs the row matrix from the public tape. -/
def rowMixingMatrix {R I : Type*} [Ring R] [DecidableEq I]
    (steps : List (RowShearStep R I)) : Matrix I I R :=
  applyRowShears steps (1 : Matrix I I R)

theorem rowMixingMatrix_mulVec {R I : Type*} [Ring R] [DecidableEq I] [Fintype I]
    (steps : List (RowShearStep R I)) (v : I → R) :
    (rowMixingMatrix steps).mulVec v = applyRowShears steps v := by
  rw [rowMixingMatrix, applyRowShears_mulVec, Matrix.one_mulVec]

set_option backward.isDefEq.respectTransparency false in
theorem applyRowShears_mul {R I J K : Type*} [Ring R] [DecidableEq I] [Fintype J]
    (steps : List (RowShearStep R I)) (A : Matrix I J R) (B : Matrix J K R) :
    @HMul.hMul (Matrix I J R) (Matrix J K R) (Matrix I K R) _ (applyRowShears steps A) B = applyRowShears steps (A * B) := by
  induction steps generalizing A with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyRowShears, ih]
    apply congrArg (applyRowShears ss)
    funext i k
    by_cases hi : i = s.target
    · subst i
      simp [rowShear, Matrix.mul_apply, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    · simp [rowShear, Matrix.mul_apply, hi]

theorem rowMixingMatrix_mul {R I J : Type*} [Ring R] [DecidableEq I] [Fintype I]
    (steps : List (RowShearStep R I)) (A : Matrix I J R) :
    rowMixingMatrix steps * A = applyRowShears steps A := by
  rw [rowMixingMatrix, applyRowShears_mul, Matrix.one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem mixedMatrix_eq_product {R I J : Type*} [Ring R]
    [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (steps : List (RowShearStep R I)) (pi : Equiv.Perm J) (signs : J → Bool)
    (A : Matrix I J R) :
    mixedMatrix steps pi signs A = rowMixingMatrix steps * A * signedColumnMatrix pi signs := by
  rw [rowMixingMatrix_mul, mul_signedColumnMatrix]
  rfl

/-- Cyclic successor of a row index, without relying on a positive-size typeclass. -/
def cyclicNext {n : Nat} (hn : 1 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

theorem cyclicNext_ne {n : Nat} (hn : 1 < n) (i : Fin n) : cyclicNext hn i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (i.val + 1) % n = i.val at he
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at he
    omega
  · have hi' : i.val + 1 = n := by omega
    rw [hi', Nat.mod_self] at he
    omega

/-- The source's chronological tape: add `c_i` times current row `i+1 mod n`
to row `i`, in increasing row-index order. -/
def cyclicRowShears {R : Type*} {n : Nat} (hn : 1 < n) (coeffs : Fin n → R) :
    List (RowShearStep R (Fin n)) :=
  List.ofFn fun i => ⟨i, cyclicNext hn i, coeffs i, cyclicNext_ne hn i⟩

theorem cyclicRowShears_length {R : Type*} {n : Nat} (hn : 1 < n)
    (coeffs : Fin n → R) : (cyclicRowShears hn coeffs).length = n := by
  simp [cyclicRowShears]

theorem cyclicRowShears_inverse {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {n : Nat} (hn : 1 < n) (coeffs : Fin n → R) (v : Fin n → M) :
    undoRowShears (cyclicRowShears hn coeffs)
      (applyRowShears (cyclicRowShears hn coeffs) v) = v :=
  undoRowShears_applyRowShears _ v

section EncodedWitnesses

open RingEncoding

variable {q d : Nat} [Fact (1 < q)]

/-- The power-basis quotient encoding commutes with integer coefficient signs. -/
theorem encode_signAction (hd : 0 < d) (b : Bool) (v : Fin d → Int) :
    encode (q := q) hd (signAction b v) = signAction b (encode hd v) := by
  cases b with
  | false => rfl
  | true =>
    change encode (q := q) hd (fun k => -v k) = -encode hd v
    simpa using encode_scale (q := q) hd (-1) v

theorem encode_signedPermute {J : Type*} (hd : 0 < d)
    (pi : Equiv.Perm J) (signs : J → Bool) (v : J → Fin d → Int) :
    (fun j => encode (q := q) hd (signedPermute pi signs v j)) =
      signedPermute pi signs (fun j => encode hd (v j)) := by
  funext j
  exact encode_signAction hd (signs j) (v (pi j))

theorem encode_signedUnpermute {J : Type*} (hd : 0 < d)
    (pi : Equiv.Perm J) (signs : J → Bool) (v : J → Fin d → Int) :
    (fun j => encode (q := q) hd (signedUnpermute pi signs v j)) =
      signedUnpermute pi signs (fun j => encode hd (v j)) := by
  exact encode_signedPermute hd pi.symm (fun j => signs (pi.symm j)) v

/-- Matrix equality over the actual quotient ring plus the full original
integer-coefficient norm. This does not take norms of modular representatives. -/
def EncodedShortRelation {I J : Type*} [Fintype J] (hd : 0 < d)
    (B : Int) (A : Matrix I J (Rq q d)) (u : I → Rq q d)
    (v : J → Fin d → Int) : Prop :=
  A.mulVec (fun j => encode hd (v j)) = u ∧ coefficientNormSq v ≤ B ^ 2

/-- Exact relation equivalence for every public mixing tape and every integer
answer; extraction restores the unmixed witness with the identical norm bound. -/
theorem mixed_encoded_relation_iff {I J : Type*} [DecidableEq I] [Fintype J]
    (hd : 0 < d) (B : Int) (steps : List (RowShearStep (Rq q d) I))
    (pi : Equiv.Perm J) (signs : J → Bool) (A : Matrix I J (Rq q d))
    (u : I → Rq q d) (z : J → Fin d → Int) :
    EncodedShortRelation hd B (mixedMatrix steps pi signs A) (applyRowShears steps u) z ↔
      EncodedShortRelation hd B A u (signedUnpermute pi signs z) := by
  unfold EncodedShortRelation
  rw [mixedMatrix_equation_iff, encode_signedUnpermute, signedUnpermute_coefficientNormSq]

/-- Forward compilation preserves the complete integer-coefficient relation. -/
theorem mixed_encoded_forward {I J : Type*} [DecidableEq I] [Fintype J]
    (hd : 0 < d) (B : Int) (steps : List (RowShearStep (Rq q d) I))
    (pi : Equiv.Perm J) (signs : J → Bool) (A : Matrix I J (Rq q d))
    (u : I → Rq q d) (a : J → Fin d → Int)
    (ha : EncodedShortRelation hd B A u a) :
    EncodedShortRelation hd B (mixedMatrix steps pi signs A) (applyRowShears steps u)
      (signedPermute pi signs a) := by
  rwa [mixed_encoded_relation_iff, signedUnpermute_signedPermute]

end EncodedWitnesses

end NuSeal.CompilerMixing
