import Theoretical.Encryption.InnerMatrixSchemeCompiler

/-! # Exact finite tape counts and original norm budget

These are algebraic/counting statements about the actual algorithms. They do
not identify the biased finite laws with ideal uniform or Gaussian laws.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

def Config.keyTapeLength (c : Config) : Nat :=
  c.n * c.m * c.residueWidth + c.rankWidth

def Config.encryptionTapeLength (c : Config) : Nat :=
  (2 * c.n + 1) * c.residueWidth + (c.m + c.k + 1) * c.noiseWidth

theorem keyTape_card (c : Config) : Fintype.card (KeyTape c) = 2 ^ c.keyTapeLength := by
  simp only [KeyTape, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ← pow_mul, ← pow_add]
  congr 1
  unfold Config.keyTapeLength
  ring

theorem encryptionTape_card (c : Config) :
    Fintype.card (EncryptionTape c) = 2 ^ c.encryptionTapeLength := by
  simp only [EncryptionTape, NoiseTape, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add]
  congr 1
  unfold Config.encryptionTapeLength
  ring

theorem residue_val (c : Config) (bits : Fin c.residueWidth → Bool) :
    (residue c bits).val = bitsNat bits % c.q := by simp [residue, ZMod.val_natCast]

/-- Every original coordinate is included in the integer norm, before modular reduction. -/
def secretIntegerVector (c : Config) (sk : SecretKey c) : Column c → Int :=
  Sum.elim (fun i => if sk.1 i then 1 else 0) sk.2

def secretNormSq (c : Config) (sk : SecretKey c) : Int :=
  ∑ i, secretIntegerVector c sk i ^ 2

theorem bit_square (b : Bool) : (if b then (1 : Int) else 0) ^ 2 =
    ((if b then 1 else 0 : Nat) : Int) := by cases b <;> norm_num

theorem secretNormSq_eq (c : Config) (sk : SecretKey c) :
    secretNormSq c sk = (weight sk.1 : Int) + KEWitnessEncoding.normSq sk.2 := by
  simp only [secretNormSq, secretIntegerVector, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, bit_square, weight, Nat.cast_sum, KEWitnessEncoding.normSq]

theorem secretNormSq_le_K0 (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (hz : KEWitnessEncoding.normSq sk.2 ≤ (c.radius : Int) ^ 2) :
    secretNormSq c sk ≤ (c.K0 : Int) := by
  rw [secretNormSq_eq, hk.2.1]
  simp only [Config.K0, Nat.cast_add, Nat.cast_pow]
  exact add_le_add (le_refl (c.h : Int)) hz

/-- The residual integer whose modular image determines nearest-center decoding. -/
def errorInteger (c : Config) (sk : SecretKey c) (tape : EncryptionTape c) : Int :=
  sampleNoise c tape.2.2.2 -
    ∑ i, (if sk.1 i then (1 : Int) else 0) * sampleNoise c (tape.2.1 i) -
    ∑ i, sk.2 i * sampleNoise c (tape.2.2.1 i)

theorem encryptTape_residual_integer (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (b : Bool) (tape : EncryptionTape c) :
    residual c sk (encryptTape c pk b tape) =
      (c.delta : ZMod c.q) * bitScalar c b + (errorInteger c sk tape : ZMod c.q) := by
  rw [encryptTape_residual c pk sk hk]
  simp only [errorInteger, Int.cast_sub, Int.cast_sum, Int.cast_mul, dotProduct,
    bitScalar, Int.cast_ite, Int.cast_one, Int.cast_zero]
  ring

namespace Generated
variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

theorem every_tape_norm_bound (point : Fin a → Bool) (code : Fin s → Bool)
    (data : Data g N) (hp : g.eval code point = true) :
    secretNormSq (config g N) (secret g N point code data) ≤ ((config g N).K0 : Int) := by
  apply secretNormSq_le_K0 _ (publish g N code data) _ (every_tape_valid g N point code data hp)
  have h := (answer_relation g N point code data.1 hp).2
  rw [statement_radius] at h
  exact h

end Generated
end NuSeal.InnerMatrixScheme

#print axioms NuSeal.InnerMatrixScheme.keyTape_card
#print axioms NuSeal.InnerMatrixScheme.encryptionTape_card
#print axioms NuSeal.InnerMatrixScheme.encryptTape_residual_integer
#print axioms NuSeal.InnerMatrixScheme.Generated.every_tape_norm_bound
