module

public import Statement.OriginalScalar

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA

abbrev Row := Fin (m + bits)
abbrev Response := Row → ZMod q
abbrev Mask := Fin n → Fin q
abbrev GridTape := Row → Word 1094

def entry (pk : PublicKey) (j : Row) (i : Fin n) : Nat :=
  if h : j.val < m then (pk.1 i ⟨j.val, h⟩).val
  else (pk.2 i ⟨j.val-m, by have := j.isLt; omega⟩).val

def linear (pk : PublicKey) (r : Mask) (j : Row) : Nat := ∑ i, entry pk j i * (r i).val
set_option exponentiation.threshold 1200 in
def mask (t : Fin n → Word 1093) : Mask := fun i => residueWord (by decide) (t i).toFin
def shift (s : Word bits) (j : Row) : Nat :=
  if m ≤ j.val ∧ s.getLsbD (j.val-m) = true then (q-1)/2 else 0

def response (pk : PublicKey) (r : Mask) (e : Row → ℤ) : Response :=
  fun j => ((linear pk r j : ℤ) + e j : ℤ)
def gridCipher (y : Response) (u : GridTape) : Cipher := fun j => roundGrid (y j).val (u j)
def offset (s : Word bits) : Response := fun j => (shift s j : Nat)

def quantError (a : Nat) (u : Word 1094) : ℤ :=
  let v := grid*a % q
  (if u.toNat % q < v then (q : ℤ) else 0) - v

def LegalKey (pk : PublicKey) (x : Secret) : Prop :=
  (∀ j, coeffNormSq (x j) ≤ (1600 : ℤ)^2) ∧
  ∀ i j, ((pk.2 i j).val : ZMod q) = ∑ k, ((pk.1 i k).val : ZMod q) * (x j k : ZMod q)

def projection (x : Fin m → ℤ) (j : Fin bits) (v : Row → ℤ) : ℤ :=
  v ⟨m+j.val, by have := j.isLt; omega⟩ - ∑ i, x i * v ⟨i.val, by have := i.isLt; omega⟩

def residual (pk : PublicKey) (x : Secret) (s : Word bits) (t : EncryptionTape)
    (j : Fin bits) : ℤ :=
  let e := fun i => errorValue (t.2.1 i)
  let y := response pk (mask t.1) e + offset s
  projection (x j) j fun i => grid * e i + quantError (y i).val (t.2.2 i)

noncomputable def batchFailure (pk : PublicKey) (x : Secret) (s : Word bits) : ℝ :=
  mean fun t : EncryptionTape => indicator (decide (decode x (encrypt pk s t) ≠ some s))

end NuSeal.OriginalScalar
