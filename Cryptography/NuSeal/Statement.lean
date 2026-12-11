module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Definitions and theorem statements for the original scalar NuSeal paper. -/
namespace NuSeal

open scoped BigOperators

def coeffNormSq {r : Nat} (y : Fin r → ℤ) : ℤ := ∑ i, y i ^ 2

def rowEval {r t : Nat} (S : Fin t → Fin r → ℤ) (y : Fin r → ℤ) (j : Fin t) : ℤ :=
  ∑ i, S j i * y i

def BinaryMatrix {r t : Nat} (S : Fin t → Fin r → ℤ) : Prop :=
  ∀ j i, S j i = 0 ∨ S j i = 1

def OriginalRelation {r t z : Nat} (q B F : ℤ) (S : Fin t → Fin r → ℤ)
    (rhs : Fin t → ℤ) (x y : Fin r → ℤ) (filler : Fin z → ℤ) : Prop :=
  (∀ i, Int.ModEq q (x i) (F * y i)) ∧ (∀ j, Int.ModEq q (rowEval S y j) (rhs j)) ∧
  coeffNormSq x + coeffNormSq y + coeffNormSq filler ≤ B ^ 2

def CoreRelation {r t : Nat} (B F : ℤ) (S : Fin t → Fin r → ℤ)
    (rhs : Fin t → ℤ) (y : Fin r → ℤ) : Prop :=
  (∀ j, rowEval S y j = rhs j) ∧ (1 + F ^ 2) * coeffNormSq y ≤ B ^ 2

def ExactYes {r t : Nat} (S : Fin t → Fin r → ℤ) (K : ℤ) : Prop :=
  ∃ c : Fin r → ℤ, (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ j, rowEval S c j = 1) ∧ coeffNormSq c ≤ K

def GapNo {r t : Nat} (S : Fin t → Fin r → ℤ) (K : ℤ) : Prop :=
  ∀ cover : Finset (Fin r), (∀ j, ∃ i ∈ cover, S j i = 1) → 32 * K < cover.card

def Supported {r t : Nat} (z : Nat) (q B F : ℤ) (S : Fin t → Fin r → ℤ) : Prop :=
  ∃ x y : Fin r → ℤ, ∃ filler : Fin z → ℤ, OriginalRelation q B F S (fun _ => 1) x y filler

structure Packet (Core : Type) (b τ : Nat) where
  core : Core
  confirmation : BitVec τ
  masked : BitVec b
  auth : BitVec τ
deriving DecidableEq

def sealPacket {Core : Type} {b τ : Nat} (enc : BitVec b → Core) (j : BitVec b → BitVec τ)
    (h : BitVec b → BitVec b) (tag : BitVec b → BitVec b → BitVec τ)
    (s m : BitVec b) : Packet Core b τ :=
  let y := m ^^^ h s
  ⟨enc s, j s, y, tag s y⟩

def openPacket {Core : Type} [DecidableEq Core] {b τ : Nat} (enc : BitVec b → Core)
    (dec : Core → Option (BitVec b)) (j : BitVec b → BitVec τ) (h : BitVec b → BitVec b)
    (tag : BitVec b → BitVec b → BitVec τ) (p : Packet Core b τ) : Option (BitVec b) := do
  let s ← dec p.core
  if p.core = enc s ∧ p.confirmation = j s ∧ p.auth = tag s p.masked then
    return p.masked ^^^ h s
  else none

def indicator (e : Bool) : ℝ := if e then 1 else 0

noncomputable def mass {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (e : Ω → Bool) : ℝ :=
  ∑ ω, w ω * indicator (e ω)

def BlockEquivalence : Prop :=
  ∀ {r t z : Nat} (q B F : ℤ) (S : Fin t → Fin r → ℤ)
    (rhs : Fin t → ℤ) (y : Fin r → ℤ), 0 < q → 0 ≤ B → 0 ≤ F →
    BinaryMatrix S → (∀ j, |rhs j| ≤ 1) → (F + 1) * B < q → r * B + 1 < q →
    ((∃ x : Fin r → ℤ, ∃ filler : Fin z → ℤ, OriginalRelation q B F S rhs x y filler) ↔
      CoreRelation B F S rhs y)

def RadiusInterval : Prop :=
  ∀ (B F R N w : ℤ), 0 ≤ F → 0 < R → w ≤ R ^ 2 → 4 * R ^ 2 ≤ N →
    16 * R ≤ B → 3 * B ≤ 4 * (F * R) → 4 * (F * R) ≤ 3 * B + 4 * R →
    (1 + F ^ 2) * w ≤ B ^ 2 ∧ B ^ 2 < (1 + F ^ 2) * N

def SupportGap : Prop :=
  ∀ {r t z : Nat} (S : Fin t → Fin r → ℤ) (q B F K : ℤ),
    BinaryMatrix S → 0 < q → 0 ≤ B → 0 ≤ F → (F + 1) * B < q → r * B + 1 < q →
    (1 + F ^ 2) * K ≤ B ^ 2 → B ^ 2 < (1 + F ^ 2) * (32 * K) →
    (ExactYes S K → Supported z q B F S) ∧
    (GapNo S K → ¬ Supported z q B F S)

def ScalarCancellation : Prop :=
  ∀ {q n m : Nat} (A : Fin n → Fin m → ZMod q) (x e : Fin m → ZMod q)
    (r : Fin n → ZMod q) (payload e₀ : ZMod q),
    ((∑ i, (∑ j, A i j * x j) * r i) + e₀ + payload) -
      (∑ j, x j * ((∑ i, A i j * r i) + e j)) =
      payload + e₀ - ∑ j, x j * e j

def AuthenticatedRoundtrip : Prop :=
  ∀ {b τ : Nat} {Core : Type} [DecidableEq Core]
    (enc : BitVec b → Core) (dec : Core → Option (BitVec b))
    (j : BitVec b → BitVec τ) (h : BitVec b → BitVec b)
    (tag : BitVec b → BitVec b → BitVec τ) (s m : BitVec b),
    dec (enc s) = some s → openPacket enc dec j h tag (sealPacket enc j h tag s m) = some m

def FreshChallengeQuery : Prop :=
  ∀ {b τ : Nat} {Core : Type} [DecidableEq Core]
    (enc : BitVec b → Core) (dec : Core → Option (BitVec b))
    (j : BitVec b → BitVec τ) (h : BitVec b → BitVec b)
    (tag : BitVec b → BitVec b → BitVec τ) (s m : BitVec b)
    (p : Packet Core b τ), p ≠ sealPacket enc j h tag s m → dec p.core = some s →
    (openPacket enc dec j h tag p).isSome →
    p.masked ≠ (sealPacket enc j h tag s m).masked ∧ p.auth = tag s p.masked

def CachedSeedUnique : Prop :=
  ∀ {Seed Core : Type} (enc : Seed → Core) (dec : Core → Option Seed)
    {s t : Seed}, dec (enc s) = some s → dec (enc t) = some t → enc s = enc t → s = t

def CcaLoss : Prop :=
  ∀ {Ω : Type} [Fintype Ω] {Q D : Nat} (w : Ω → ℝ)
    (real ideal hit : Ω → Bool) (fail : Fin (Q + 1) → Ω → Bool)
    (guess : Fin D → Ω → Bool) (δ f g fresh gap : ℝ),
    (∀ ω, 0 ≤ w ω) → mass w ideal = 1 / 2 →
    (∀ ω, real ω ≠ ideal ω → hit ω = true ∨
      (∃ i, fail i ω = true) ∨ (∃ i, guess i ω = true)) →
    (∀ i, mass w (fail i) ≤ δ) → (∀ i, mass w (guess i) ≤ g) →
    fresh ≤ f → |mass w hit - fresh| ≤ gap →
    |mass w real - 1 / 2| ≤ gap + f + (Q + 1 : Nat) * δ + D * g

def IndependentListCount : Prop :=
  ∀ {Ω Seed : Type} [Fintype Ω] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    (w : Ω → ℝ) (seeds : Ω → Finset Seed) (Q : Nat),
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 → (∀ ω, (seeds ω).card ≤ Q) →
    (∑ ω, ∑ s, (w ω / Fintype.card Seed) * indicator (decide (s ∈ seeds ω))) ≤
      (Q : ℝ) / Fintype.card Seed

def ProfileComparison : Prop :=
  ∀ (eps eta hash kappa cpa dlwe : ℝ), eta ≤ 5 * eps / 4 →
    hash ≤ eps / 4 → kappa ≤ eps + 256 * eta + 256 * hash →
    cpa ≤ 2 * dlwe + 2 * kappa + 4 * eps →
    kappa ≤ 385 * eps ∧ cpa ≤ 2 * dlwe + 774 * eps

def ProfileTail : Prop :=
  283 * 347 * (1 + 1600 ^ 2) * (4 * 65536 ^ 2 * 134217 ^ 2 + 68719476767 ^ 2)
    < (500 * 2 * 65536 ^ 2 * 17179709191 ^ 2 : Nat)


/-- Ceiling square root, including the value at zero. -/
def ceilRoot (a : Nat) : Nat := if a = 0 then 0 else (a - 1).sqrt + 1

def scalarWidth (h : Nat) : Nat := 2^h * (2*h + 19) + 42

/-- The original dyadic schedule. The modulus proof uses only its lower bound. -/
def ScalarFamilyGap : Prop :=
  ∀ {r t z h K q : Nat} (S : Fin t → Fin r → ℤ), 4 ≤ h → 0 < K →
    r + t ≤ 2^h → 4*K ≤ 2^h → 65536*(2^h)^2 ≤ q → BinaryMatrix S →
    let B := ceilRoot (64 * scalarWidth h)
    let R := ceilRoot K
    let F := (3*B-1)/(4*R)+1
    (ExactYes S K → Supported z q B F S) ∧ (GapNo S K → ¬ Supported z q B F S)


def clipColumn {m : Nat} (B : Nat) (x : Fin m → ℤ) : Fin m → ℤ :=
  if coeffNormSq x ≤ (B : ℤ)^2 then x else fun _ => 0

def boxValue {w : Nat} (B : Nat) (a : Fin (2^w)) : ℤ := (a.val % (2*B+1) : Nat) - (B : ℤ)

def sampleColumn {m k w : Nat} (B : Nat) (selector : Fin (2^w))
    (main : Fin m → ℤ) (box : Fin m → Fin (2^k)) : Fin m → ℤ :=
  clipColumn B (if selector.val = 0 then (fun i => boxValue B (box i)) else main)

def residueWord {q l : Nat} (hq : 0 < q) (a : Fin (2^l)) : Fin q :=
  ⟨a.val % q, Nat.mod_lt _ hq⟩

def syndrome {n m q : Nat} (A : Fin n → Fin m → Fin q) (x : Fin m → ℤ) (i : Fin n) : ZMod q :=
  ∑ j, (A i j).val * (x j : ZMod q)

/-- Exact image of the scalar key generator on independent finite tapes. Any main
sampler is allowed because the positive-mass box branch reaches the whole ball. -/
def FiniteKeySupport : Prop :=
  ∀ {n m t q B l k w : Nat} {M : Type} [Nonempty M] (main : M → Fin m → ℤ)
    (hq : 0 < q) (A : Fin n → Fin m → Fin q) (U : Fin n → Fin t → ZMod q),
    q ≤ 2^l → 2*B+1 ≤ 2^k →
    ((∃ a : Fin n → Fin m → Fin (2^l), ∃ sel : Fin t → Fin (2^w), ∃ v : Fin t → M,
        ∃ box : Fin t → Fin m → Fin (2^k), (∀ i j, residueWord hq (a i j) = A i j) ∧
          (∀ i j, syndrome A (sampleColumn B (sel j) (main (v j)) (box j)) i = U i j)) ↔
     (∃ X : Fin t → Fin m → ℤ, (∀ j, coeffNormSq (X j) ≤ (B : ℤ)^2) ∧
        ∀ i j, syndrome A (X j) i = U i j))

end NuSeal
