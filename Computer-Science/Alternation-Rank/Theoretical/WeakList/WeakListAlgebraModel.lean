import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.OfFn

namespace NPOracle.WeakList

/-- Minimal computable field operations, shared between arbitrary abstract fields
and the fixed-width `BinaryResidue.Coefficients h` representation. -/
structure RingOps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  inv : α → α
  eq : α → α → Bool

namespace RingOps

/-- Canonical field operations on a Lean field with decidable equality. -/
def ofField (F : Type) [Field F] [DecidableEq F] : RingOps F where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  inv := (·⁻¹)
  eq a b := decide (a = b)

/-- A map preserving all `RingOps` primitives. -/
structure Hom {α β : Type} (R : RingOps α) (S : RingOps β) (f : α → β) : Prop where
  map_zero : f R.zero = S.zero
  map_one : f R.one = S.one
  map_add : ∀ x y, f (R.add x y) = S.add (f x) (f y)
  map_sub : ∀ x y, f (R.sub x y) = S.sub (f x) (f y)
  map_mul : ∀ x y, f (R.mul x y) = S.mul (f x) (f y)
  map_inv : ∀ x, f (R.inv x) = S.inv (f x)
  map_eq : ∀ x y, R.eq x y = S.eq (f x) (f y)

end RingOps

section Generic

variable {α : Type} (R : RingOps α)

/-- Smallest index `i < n` with `p i = true`, or `n` if none exists. -/
def findFirst {n : Nat} (p : Fin n → Bool) : Nat :=
  ((List.finRange n).find? p).elim n Fin.val

/-- Compact `some` entries of a fixed-size `Option` vector to the front,
preserving order and padding the remainder with `none`. -/
def compactOpt {β : Type} {n : Nat} (k : Nat) (xs : Fin n → Option β) : Fin k → Option β :=
  let kept := (List.ofFn xs).filterMap id
  fun i => kept[i.val]?

/-- Sum a fixed-length vector using `R.add` and `R.zero` (right fold). -/
def vecSum {n : Nat} (v : Fin n → α) : α :=
  (List.ofFn v).foldr R.add R.zero

/-- Dot product of two length-`n` vectors. -/
def dotProd {n : Nat} (u v : Fin n → α) : α :=
  vecSum R fun i => R.mul (u i) (v i)

/-- Raise `x` to the `k`-th power by repeated multiplication. -/
def ringPow (x : α) : Nat → α
  | 0 => R.one
  | k + 1 => R.mul x (ringPow x k)

/-! ### Gauss–Jordan kernel solver -/

/-- Index of the first nonzero entry in a row vector, or `n` if all-zero. -/
def firstNonzero {n : Nat} (row : Fin n → α) : Nat :=
  findFirst fun c => !(R.eq (row c) R.zero)

/-- Single Gauss–Jordan elimination step using row `r` (when `r < m`). -/
def gjStep {m n : Nat} (r : Nat) (A : Fin m → Fin n → α) : Fin m → Fin n → α :=
  if hr : r < m then
    let p := firstNonzero R (A ⟨r, hr⟩)
    if hp : p < n then
      let invP := R.inv (A ⟨r, hr⟩ ⟨p, hp⟩)
      fun i j =>
        if i.val = r then
          R.mul invP (A ⟨r, hr⟩ j)
        else
          R.sub (A i j) (R.mul (R.mul (A i ⟨p, hp⟩) invP) (A ⟨r, hr⟩ j))
    else A
  else A

/-- Iterate `gjStep` over the first `t` rows. -/
def gjIter {m n : Nat} (A : Fin m → Fin n → α) : Nat → (Fin m → Fin n → α)
  | 0 => A
  | t + 1 => gjStep R t (gjIter A t)

/-- Extract a nonzero kernel vector from an `m × n` matrix (valid when `m < n`). -/
def gaussKernel {m n : Nat} (A : Fin m → Fin n → α) : Fin n → α :=
  let B := gjIter R A m
  let pivRow (c : Fin n) : Nat := findFirst fun r : Fin m => decide (firstNonzero R (B r) = c.val)
  let freeCol : Nat := findFirst fun c : Fin n => decide (pivRow c = m)
  if hf : freeCol < n then
    fun c =>
      if c.val = freeCol then R.one
      else
        let r := pivRow c
        if hr : r < m then R.sub R.zero (B ⟨r, hr⟩ ⟨freeCol, hf⟩) else R.zero
  else fun _ => R.zero

/-! ### Fixed-width univariate polynomial arithmetic -/

/-- `1 + natDegree p`, or `0` for the zero polynomial. -/
def polyLen {M : Nat} (p : Fin M → α) : Nat :=
  M - findFirst fun i : Fin M => !(R.eq (p ⟨M - 1 - i.val, by omega⟩) R.zero)

def polyZero (M : Nat) : Fin M → α := fun _ => R.zero

def polyOne (M : Nat) : Fin M → α := fun i => if i.val = 0 then R.one else R.zero

def polyX (M : Nat) : Fin M → α := fun i => if i.val = 1 then R.one else R.zero

def polyAdd {M : Nat} (p q : Fin M → α) : Fin M → α :=
  fun i => R.add (p i) (q i)

def polyScale {M : Nat} (c : α) (p : Fin M → α) : Fin M → α :=
  fun i => R.mul c (p i)

def polyEval {M : Nat} (p : Fin M → α) (x : α) : α :=
  (List.ofFn p).foldr (fun c acc => R.add c (R.mul x acc)) R.zero

/-- Product of two polynomials of width `M` into width `2 * M`. -/
def polyMul {M : Nat} (p q : Fin M → α) : Fin (2 * M) → α :=
  fun k => vecSum R fun i : Fin M =>
    if hi : i.val ≤ k.val ∧ k.val - i.val < M then
      R.mul (p i) (q ⟨k.val - i.val, hi.2⟩)
    else R.zero

/-- One step of Euclidean polynomial division reducing `a` modulo `b`. -/
def polyDivStep {M : Nat} (b : Fin M → α) (a : Fin M → α) : Fin M → α :=
  let da := polyLen R a
  let db := polyLen R b
  if h : 0 < db ∧ db ≤ da then
    have hda : da - 1 < M := Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos) (Nat.sub_le _ _)
    have hdb : db - 1 < M := Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) (Nat.sub_le _ _)
    let shift := da - db
    let factor := R.mul (a ⟨da - 1, hda⟩) (R.inv (b ⟨db - 1, hdb⟩))
    fun i =>
      if hi : shift ≤ i.val then
        R.sub (a i) (R.mul factor (b ⟨i.val - shift, by have := i.isLt; omega⟩))
      else a i
  else a

/-- Iterate `polyDivStep` `t` times. -/
def polyModIter {M : Nat} (b a : Fin M → α) : Nat → (Fin M → α)
  | 0 => a
  | t + 1 => polyDivStep R b (polyModIter b a t)

/-- Polynomial remainder `a mod b` (for `b ≠ 0`). -/
def polyMod {M : Nat} (a b : Fin M → α) : Fin M → α :=
  polyModIter R b a M

/-- One step of the Euclidean GCD algorithm on width-`M` polynomials. -/
def polyGcdStep {M : Nat} (st : (Fin M → α) × (Fin M → α)) :
    (Fin M → α) × (Fin M → α) :=
  if polyLen R st.2 = 0 then st else (st.2, polyMod R st.1 st.2)

/-- Iterate `polyGcdStep` `t` times. -/
def polyGcdIter {M : Nat} (st : (Fin M → α) × (Fin M → α)) :
    Nat → (Fin M → α) × (Fin M → α)
  | 0 => st
  | t + 1 => polyGcdStep R (polyGcdIter st t)

/-- Monic-up-to-unit Euclidean GCD of two width-`M` polynomials. -/
def polyGcd {M : Nat} (a b : Fin M → α) : Fin M → α :=
  (polyGcdIter R (a, b) (M + 1)).1

/-- Square `a` modulo `f` (using doubled width `2 * M` internally). -/
def polyFrobStep {M : Nat} (f a : Fin M → α) : Fin M → α :=
  let sq := polyMul R a a
  let fPad : Fin (2 * M) → α := fun i => if hi : i.val < M then f ⟨i.val, hi⟩ else R.zero
  let rem := polyMod R sq fPad
  fun i => rem ⟨i.val, by omega⟩

/-- Compute `a^(2^k) mod f` in `k` squaring steps. -/
def polyFrobPow {M : Nat} (f a : Fin M → α) : Nat → (Fin M → α)
  | 0 => a
  | k + 1 => polyFrobStep R f (polyFrobPow f a k)

/-- State `(acc, cur)` computing `∑_{i=0}^{k-1} a^(2^i) mod f`. -/
def polyTraceIter {M : Nat} (f a : Fin M → α) :
    Nat → (Fin M → α) × (Fin M → α)
  | 0 => (polyZero R M, polyMod R a f)
  | k + 1 =>
    let st := polyTraceIter f a k
    (polyAdd R st.1 st.2, polyFrobStep R f st.2)

/-- Characteristic-2 trace polynomial `Tr(r * X) mod f = ∑_{i=0}^{h-1} (r * X)^(2^i) mod f`. -/
def polyTrace {M : Nat} (h : Nat) (f : Fin M → α) (r : α) : Fin M → α :=
  (polyTraceIter R f (polyScale R r (polyX R M)) h).1

/-- One parallel trace-splitting round of Cantor–Zassenhaus in characteristic 2. -/
def czRound {M : Nat} (h : Nat) (r : α) (st : Fin M → Option (Fin M → α)) :
    Fin M → Option (Fin M → α) :=
  let cands : Fin (2 * M) → Option (Fin M → α) := fun idx =>
    let i : Fin M := ⟨idx.val / 2, by omega⟩
    match st i with
    | none => none
    | some g =>
      let tr := polyTrace R h g r
      let rhs := if idx.val % 2 = 0 then tr else polyAdd R tr (polyOne R M)
      let part := polyGcd R g rhs
      if 2 ≤ polyLen R part then some part else none
  compactOpt M cands

/-- Iterate `czRound` over a finite array of random multipliers `rs`. -/
def czIter {M t : Nat} (h : Nat) (rs : Fin t → α) (init : Fin M → Option (Fin M → α)) :
    Nat → (Fin M → Option (Fin M → α))
  | 0 => init
  | k + 1 =>
    if hk : k < t then czRound R h (rs ⟨k, hk⟩) (czIter h rs init k)
    else czIter h rs init k

/-- Extract the distinct roots of `f` in `𝔽_{2^h}` using shared multipliers `rs`. -/
def czRoots {M t : Nat} (h : Nat) (rs : Fin t → α) (f : Fin M → α) : Fin M → Option α :=
  if polyLen R f ≤ 1 then fun _ => none
  else
    let xp := polyFrobPow R f (polyX R M) h
    let g := polyGcd R f (polyAdd R xp (polyX R M))
    let init : Fin M → Option (Fin M → α) :=
      fun i => if i.val = 0 ∧ 2 ≤ polyLen R g then some g else none
    let split := czIter R h rs init t
    fun i =>
      match split i with
      | none => none
      | some p =>
        if hdeg : polyLen R p = 2 then
          have hle : polyLen R p ≤ M := Nat.sub_le _ _
          have h0 : 0 < M := by omega
          have h1 : 1 < M := by omega
          some (R.sub R.zero (R.mul (p ⟨0, h0⟩) (R.inv (p ⟨1, h1⟩))))
        else none

/-! ### Bivariate polynomial arithmetic & Sudan root extraction -/

/-- A bivariate polynomial `∑_{i < K, j < L} P i j · T^i · Y^j`. -/
abbrev Bivar (α : Type) (K L : Nat) := Fin K → Fin L → α

/-- One Horner step evaluating `R(T, b + T * Y')`. -/
def bivarHornerStep {K L : Nat} (P : Bivar α K L) (j : Nat) (b : α)
    (acc : Bivar α K L) : Bivar α K L :=
  fun i k =>
    let base := if hj : j < L ∧ k.val = 0 then P i ⟨j, hj.1⟩ else R.zero
    let lin := R.mul b (acc i k)
    let shift := if hs : 1 ≤ i.val ∧ 1 ≤ k.val then
      acc ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ else R.zero
    R.add base (R.add lin shift)

/-- Iterate `bivarHornerStep` `s` times from top `Y`-degree `L - 1` downward. -/
def bivarShiftIter {K L : Nat} (P : Bivar α K L) (b : α) : Nat → Bivar α K L
  | 0 => fun _ _ => R.zero
  | s + 1 => bivarHornerStep R P (L - 1 - s) b (bivarShiftIter P b s)

/-- Compute `P(T, b + T * Y')` in the same `K × L` table (exact when `P` has
weighted degree `i + w * j ≤ K - 1` with `w ≥ 1`). -/
def bivarShift {K L : Nat} (P : Bivar α K L) (b : α) : Bivar α K L :=
  bivarShiftIter R P b L

/-- Evaluate `P(T, b) ∈ α[T]` as a width-`K` polynomial. -/
def bivarEvalY {K L : Nat} (P : Bivar α K L) (b : α) : Fin K → α :=
  fun i => polyEval R (P i) b

/-- Smallest `i < K` such that the `T^i` row of `P` is nonzero, or `K` if `P = 0`. -/
def bivarMinT {K L : Nat} (P : Bivar α K L) : Nat :=
  findFirst fun i : Fin K => decide (firstNonzero R (P i) < L)

/-- Divide `P(T, Y)` by its maximal common power of `T`. -/
def bivarStripT {K L : Nat} (P : Bivar α K L) : Bivar α K L :=
  let e := bivarMinT R P
  fun i k => if h : i.val + e < K then P ⟨i.val + e, h⟩ k else R.zero

/-- `P(0, Y)` as a width-`L` polynomial. -/
def bivarConstT {K L : Nat} (P : Bivar α K L) : Fin L → α :=
  fun k => if h : 0 < K then P ⟨0, h⟩ k else R.zero

/-- Update position `d` of a prefix coefficient vector to `b`. -/
def setCoeff {N : Nat} (v : Fin N → α) (d : Nat) (b : α) : Fin N → α :=
  fun i => if i.val = d then b else v i

/-- Node state in the Sudan recursive root-extraction tree:
`(prefix coefficients of h, reduced bivariate polynomial P)`. -/
abbrev SudanNode (α : Type) (D K L : Nat) := (Fin (D + 1) → α) × Bivar α K L

/-- One level of Sudan root extraction at coefficient depth `d < D`. -/
def sudanStep {D K L cap t : Nat} (h : Nat) (rs : Fin t → α) (d : Nat)
    (nodes : Fin cap → Option (SudanNode α D K L)) :
    Fin cap → Option (SudanNode α D K L) :=
  let children : Fin (cap * L) → Option (SudanNode α D K L) := fun idx =>
    let u : Fin cap := ⟨idx.val / L, by
      have := idx.isLt
      have hL : 0 < L := Nat.pos_of_ne_zero fun hz => by simp [hz] at this
      exact (Nat.div_lt_iff_lt_mul hL).mpr this⟩
    let v : Fin L := ⟨idx.val % L, by
      have := idx.isLt
      have hL : 0 < L := Nat.pos_of_ne_zero fun hz => by simp [hz] at this
      exact Nat.mod_lt _ hL⟩
    match nodes u with
    | none => none
    | some node =>
      let roots := czRoots R h rs (bivarConstT R node.2)
      match roots v with
      | none => none
      | some b =>
        let P' := bivarStripT R (bivarShift R node.2 b)
        if bivarMinT R P' < K ∧ 2 ≤ polyLen R (bivarConstT R P') then
          some (setCoeff node.1 d b, P')
        else none
  compactOpt cap children

/-- Iterate `sudanStep` for depths `0, 1, ..., s - 1`. -/
def sudanIter {D K L cap t : Nat} (h : Nat) (rs : Fin t → α)
    (init : Fin cap → Option (SudanNode α D K L)) :
    Nat → (Fin cap → Option (SudanNode α D K L))
  | 0 => init
  | s + 1 => sudanStep R h rs s (sudanIter h rs init s)

/-- Full recursive Sudan root extraction returning up to `cap` candidate
polynomials of degree `≤ D` satisfying `P(T, h(T)) = 0`. -/
def sudanExtract {D K L cap t : Nat} (h : Nat) (rs : Fin t → α) (P : Bivar α K L) :
    Fin cap → Option (Fin (D + 1) → α) :=
  let P0 := bivarStripT R P
  let init : Fin cap → Option (SudanNode α D K L) := fun i =>
    if i.val = 0 ∧ bivarMinT R P0 < K ∧ 2 ≤ polyLen R (bivarConstT R P0) then
      some (fun _ => R.zero, P0)
    else none
  let leaves := sudanIter R h rs init D
  let finals : Fin (cap * L) → Option (Fin (D + 1) → α) := fun idx =>
    let u : Fin cap := ⟨idx.val / L, by
      have := idx.isLt
      have hL : 0 < L := Nat.pos_of_ne_zero fun hz => by simp [hz] at this
      exact (Nat.div_lt_iff_lt_mul hL).mpr this⟩
    let v : Fin L := ⟨idx.val % L, by
      have := idx.isLt
      have hL : 0 < L := Nat.pos_of_ne_zero fun hz => by simp [hz] at this
      exact Nat.mod_lt _ hL⟩
    match leaves u with
    | none => none
    | some node =>
      let roots := czRoots R h rs (bivarConstT R node.2)
      match roots v with
      | none => none
      | some b =>
        let ev := bivarEvalY R node.2 b
        if polyLen R ev = 0 then some (setCoeff node.1 D b) else none
  compactOpt cap finals

end Generic

section Interpretation

open scoped Polynomial

/-- Interpret a fixed-width coefficient vector as a univariate polynomial. -/
noncomputable def vecToPoly {F : Type} [Semiring F] {M : Nat} (p : Fin M → F) : F[X] :=
  ∑ i : Fin M, Polynomial.C (p i) * Polynomial.X ^ i.val

/-- Extract a `Y`-coefficient row `∑_{i < K} P i j · T^i` as a polynomial in `F[T]`. -/
noncomputable def bivarColPoly {F : Type} [Semiring F] {K L : Nat}
    (P : Bivar F K L) (j : Fin L) : F[X] :=
  vecToPoly fun i : Fin K => P i j

/-- Interpret a `Bivar F K L` table as a bivariate polynomial in `F[T][Y]`. -/
noncomputable def bivarToPoly {F : Type} [Semiring F] {K L : Nat}
    (P : Bivar F K L) : (F[X])[X] :=
  ∑ j : Fin L, Polynomial.C (bivarColPoly P j) * Polynomial.X ^ j.val

/-- Weighted-degree support condition `P i j ≠ 0 → i + w * j ≤ W`. -/
def WeightedSupported {F : Type} [Zero F] {K L : Nat} (w W : Nat) (P : Bivar F K L) : Prop :=
  ∀ (i : Fin K) (j : Fin L), P i j ≠ 0 → i.val + w * j.val ≤ W

/-- List of all monomials `(i, j)` with `i + D * j ≤ W` indexed canonically
inside `Fin ((W + 1) * (W / D + 1))`. -/
def isWeightedMonomial (D W : Nat) (idx : Fin ((W + 1) * (W / D + 1))) : Bool :=
  decide (idx.val / (W / D + 1) + D * (idx.val % (W / D + 1)) ≤ W)

/-- List of weighted-degree monomials `{(i, j) : i + D * j ≤ W}`. -/
def weightedMonomialList (D W : Nat) : List (Nat × Nat) :=
  ((List.finRange ((W + 1) * (W / D + 1))).filter (isWeightedMonomial D W)).map fun idx =>
    (idx.val / (W / D + 1), idx.val % (W / D + 1))

/-- Assemble a `Bivar` matrix from coefficients indexed by `weightedMonomialList D W`. -/
def unpackBivar {α : Type} (R : RingOps α) (D W : Nat)
    (v : Fin (weightedMonomialList D W).length → α) : Bivar α (W + 1) (W / D + 1) :=
  let mons := weightedMonomialList D W
  fun i k =>
    let idx := findFirst fun u : Fin mons.length => decide (mons[u.val] = (i.val, k.val))
    if hu : idx < mons.length then v ⟨idx, hu⟩ else R.zero

/-- Build the interpolation matrix `(m × n)` evaluating the weighted-degree
monomials on up to `m` optional sample points `(t, y)` (missing points give zero rows). -/
def interpMatrix {α : Type} (R : RingOps α) (D W m : Nat)
    (samples : Fin m → Option (α × α)) :
    Fin m → Fin (weightedMonomialList D W).length → α :=
  let mons := weightedMonomialList D W
  fun r c =>
    match samples r with
    | none => R.zero
    | some pt =>
      let mon := mons[c.val]
      R.mul (ringPow R pt.1 mon.1) (ringPow R pt.2 mon.2)

/-- Full computable Sudan bivariate interpolation + recursive root extraction,
returning up to `W / D` candidate polynomials of degree `≤ D`. -/
def sudanDecode {α : Type} (R : RingOps α) (D W m t : Nat) (h : Nat)
    (rs : Fin t → α) (samples : Fin m → Option (α × α)) :
    Fin (W / D) → Option (Fin (D + 1) → α) :=
  let ker := gaussKernel R (interpMatrix R D W m samples)
  let P := unpackBivar R D W ker
  sudanExtract R (D := D) (K := W + 1) (L := W / D + 1) (cap := W / D) h rs P

/-- Given a candidate list of polynomials and a check point `(t₀, z)`, return
the constant term `h'(0)` iff a unique polynomial in the list satisfies `h'(t₀) = z`. -/
def filterUniqueRoot {α : Type} (R : RingOps α) {D cap : Nat}
    (cands : Fin cap → Option (Fin (D + 1) → α)) (t₀ z : α) : Option α :=
  let matches_ : Fin cap → Option (Fin (D + 1) → α) := fun i =>
    match cands i with
    | none => none
    | some p => if R.eq (polyEval R p t₀) z then some p else none
  let uniq : Fin cap → Option (Fin (D + 1) → α) := fun i =>
    match matches_ i with
    | none => none
    | some p =>
      let dup := findFirst fun j : Fin cap =>
        if j.val < i.val then
          match matches_ j with
          | none => false
          | some q => (List.finRange (D + 1)).all fun d => R.eq (p d) (q d)
        else false
      if dup = cap then some p else none
  let comp := compactOpt 2 uniq
  match comp ⟨0, by omega⟩, comp ⟨1, by omega⟩ with
  | some p, none => some (p ⟨0, Nat.succ_pos D⟩)
  | _, _ => none

/-- Deterministic set of all pairs of distinct roots in a finite field, used
to measure the Cantor–Zassenhaus separation failure event. -/
def SeparatesAll {F : Type} [Field F] {t : Nat} (h : Nat) (rs : Fin t → F)
    (S : Finset F) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    ∃ k : Fin t, (∑ i ∈ Finset.range h, (rs k * (a - b)) ^ (2 ^ i)) ≠ 0

/-- Exact (idealized) deterministic Sudan recursion tree nodes collected at
depths `0 .. D`, independent of the Cantor–Zassenhaus coins `rs`. -/
noncomputable def exactSudanNodes {F : Type} [Field F] [DecidableEq F] {K L : Nat} :
    Nat → Bivar F K L → Finset (Bivar F K L)
  | 0, P => {bivarStripT (RingOps.ofField F) P}
  | d + 1, P =>
    let prev := exactSudanNodes d P
    prev.biUnion fun Q =>
      let Q0 := vecToPoly (bivarConstT (RingOps.ofField F) Q)
      if Q0 = 0 then ∅
      else Q0.roots.toFinset.image fun b =>
        bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) Q b)

end Interpretation

end NPOracle.WeakList
