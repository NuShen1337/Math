import Theoretical.Encryption.InnerMatrixScheme

/-! # Exact finite rational Gaussian-table program from original §4.3

This file fixes the actual sampler law, including rounding and modulo bias.
No rejection, ideal Gaussian replacement, approximation or tail axiom occurs.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

def Config.tableEntries (c : Config) := 2 * c.n ^ 2 + 1
def Config.tablePrecision (c : Config) := 8 * c.n + Nat.clog 2 (8 * c.tableEntries)
def Config.tableTerms (c : Config) := 16 * c.n ^ 2 + 4 * c.tablePrecision + 32

def tableInteger (c : Config) (j : Fin c.tableEntries) : Int := (j.val : Int) - (c.n ^ 2 : Nat)

def expPartial (terms : Nat) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (terms + 1), x ^ i / (Nat.factorial i : ℚ)

/-- Round a nonnegative rational to nearest integer, choosing the upper tie. -/
def nearestTiesUp (x : ℚ) : Nat := ⌊x + 1 / 2⌋₊

def tableWeight (c : Config) (j : Fin c.tableEntries) : Nat :=
  nearestTiesUp ((2 ^ c.tablePrecision : ℚ) /
    expPartial c.tableTerms ((tableInteger c j : ℚ) ^ 2 / (2 * (c.n : ℚ) ^ 2)))

def tableCenter (c : Config) : Fin c.tableEntries := ⟨c.n ^ 2, by unfold Config.tableEntries; omega⟩

theorem expPartial_zero (terms : Nat) : expPartial terms 0 = 1 := by
  simp [expPartial, zero_pow_eq, ite_div]

theorem nearestTiesUp_nat (n : Nat) : nearestTiesUp n = n := by
  unfold nearestTiesUp
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  constructor <;> norm_num

theorem tableWeight_center (c : Config) : tableWeight c (tableCenter c) = 2 ^ c.tablePrecision := by
  have hz : tableInteger c (tableCenter c) = 0 := by
    simp only [tableInteger, tableCenter, sub_self]
  unfold tableWeight
  rw [hz]
  simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, expPartial_zero, div_one]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using nearestTiesUp_nat (2 ^ c.tablePrecision)

def tableList (c : Config) : List Nat := List.ofFn (tableWeight c)
def tableTotal (c : Config) : Nat := (tableList c).sum

theorem tableTotal_pos (c : Config) : 0 < tableTotal c := by
  have h : tableWeight c (tableCenter c) ≤ ∑ i, tableWeight c i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [tableWeight_center] at h
  have hp := Nat.two_pow_pos c.tablePrecision
  simpa only [tableTotal, tableList, List.sum_ofFn] using lt_of_lt_of_le hp h

/-- Scan the cumulative table. Zero-weight entries are skipped automatically. -/
def tableSelect : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, r => if r < a then 0 else 1 + tableSelect rest (r - a)

theorem tableSelect_lt (entries : List Nat) (r : Nat) (hr : r < entries.sum) :
    tableSelect entries r < entries.length := by
  induction entries generalizing r with
  | nil => simp at hr
  | cons a rest ih =>
    simp only [tableSelect, List.length_cons]
    split
    · omega
    · rename_i hn
      have htail : r - a < rest.sum := by simp only [List.sum_cons] at hr; omega
      have := ih (r - a) htail
      omega

/-- Exact bitlength(total)+8n, as specified (including the power-of-two case). -/
def Config.noiseWidth (c : Config) := (tableTotal c).log2 + 1 + 8 * c.n
abbrev NoiseTape (c : Config) := Fin c.noiseWidth → Bool

def sampleNoiseIndex (c : Config) (tape : NoiseTape c) : Fin c.tableEntries :=
  ⟨tableSelect (tableList c) (bitsNat tape % tableTotal c), by
    have := tableSelect_lt (tableList c) (bitsNat tape % tableTotal c)
      (Nat.mod_lt _ (tableTotal_pos c))
    simpa only [tableList, List.length_ofFn] using this⟩

def sampleNoise (c : Config) (tape : NoiseTape c) : Int := tableInteger c (sampleNoiseIndex c tape)

theorem sampleNoise_bounds (c : Config) (tape : NoiseTape c) :
    -((c.n ^ 2 : Nat) : Int) ≤ sampleNoise c tape ∧
      sampleNoise c tape ≤ ((c.n ^ 2 : Nat) : Int) := by
  have hi := (sampleNoiseIndex c tape).isLt
  unfold Config.tableEntries at hi
  simp only [sampleNoise, tableInteger]
  omega

noncomputable def noiseIndexLaw (c : Config) : FiniteRealLaw (Fin c.tableEntries) :=
  (uniform (NoiseTape c)).map (sampleNoiseIndex c)

/-- Every encryption uses independent complete residue and error words. -/
abbrev EncryptionTape (c : Config) :=
  ((Fin c.n → Fin c.residueWidth → Bool) × (Fin c.residueWidth → Bool) ×
    (Fin c.n → Fin c.residueWidth → Bool)) ×
  ((Fin c.m → NoiseTape c) × (Fin c.k → NoiseTape c) × NoiseTape c)

def parseEncryptionTape (c : Config) (tape : EncryptionTape c) : Randomness c :=
  (((fun i => residue c (tape.1.1 i)), residue c tape.1.2.1,
    (fun i => residue c (tape.1.2.2 i))),
  ((fun i => sampleNoise c (tape.2.1 i)), (fun i => sampleNoise c (tape.2.2.1 i)),
    sampleNoise c tape.2.2.2))

def encryptTape (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c) :
    Ciphertext c := encrypt c pk b (parseEncryptionTape c tape)

noncomputable def ciphertextLaw (c : Config) (pk : PublicKey c) (b : Bool) :
    FiniteRealLaw (Ciphertext c) := (uniform (EncryptionTape c)).map (encryptTape c pk b)

/-- This exact error probability includes finite noise-table and residue biases. -/
noncomputable def errorProbability (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (b : Bool) : ℝ :=
  (ciphertextLaw c pk b).prob (fun ct => decrypt c sk ct ≠ b)

theorem errorProbability_all_tapes (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (b : Bool) : errorProbability c pk sk b =
      (uniform (EncryptionTape c)).prob (fun tape => decrypt c sk (encryptTape c pk b tape) ≠ b) := by
  simp only [errorProbability, ciphertextLaw, prob_map]

theorem encryptTape_residual (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (b : Bool) (tape : EncryptionTape c) :
    residual c sk (encryptTape c pk b tape) =
      (c.delta : ZMod c.q) * bitScalar c b + (sampleNoise c tape.2.2.2 : ZMod c.q) -
        dotProduct (fun i => bitScalar c (sk.1 i))
          (fun i => (sampleNoise c (tape.2.1 i) : ZMod c.q)) -
        dotProduct (fun i => (sk.2 i : ZMod c.q))
          (fun i => (sampleNoise c (tape.2.2.1 i) : ZMod c.q)) :=
  encryption_residual c pk sk hk b (parseEncryptionTape c tape)

end NuSeal.InnerMatrixScheme
