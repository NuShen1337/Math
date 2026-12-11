import Theoretical.Compiler.CompilerParameters
import Theoretical.Transfer.CryptographicKernels
import MathlibImports

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Original §4.3 finite inner matrix encryption

The samplers below consume all fixed-length fair-bit tapes. In particular the
fixed-weight sampler uses rank modulo the binomial coefficient; it never rejects.
The original finite rational noise table is an algorithm, not an ideal Gaussian.
Statistical approximation, Gaussian tails and polynomial runtime are not claimed.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open Matrix FiniteRealLaw

/-- Numerical input to the finite algorithms. Original compiler instantiation below. -/
structure Config where
  n : Nat
  b : Nat
  q : Nat
  k : Nat
  radius : Nat
  q_pos : 0 < q

instance (c : Config) : NeZero c.q := ⟨Nat.ne_of_gt c.q_pos⟩

def Config.bq (c : Config) := 2 * c.b + 5
def Config.m (c : Config) := c.n * (c.bq + 4)
def Config.h (c : Config) := c.m / 2
def Config.K0 (c : Config) := c.h + c.radius ^ 2
def Config.delta (c : Config) := (c.q - 1) / 2
def Config.residueWidth (c : Config) := c.bq + 2 * c.n
def Config.rankWidth (c : Config) := Nat.clog 2 (c.m.choose c.h) + 2 * c.n
def Config.payloadLength (c : Config) := (c.m + c.k + 1) * c.bq

noncomputable def Config.ofCompiler (p : Compiler.Parameters) : Config where
  n := p.n
  b := p.b
  q := p.q
  k := p.coefficientCount
  radius := p.radius
  q_pos := by have := (Compiler.parameter_prime_interval p).1; omega

/-- Unsigned little-endian interpretation of exactly w fair bits. -/
def bitsNat {w : Nat} (bits : Fin w → Bool) : Nat :=
  ∑ i, if bits i then 2 ^ i.val else 0

def residue (c : Config) (bits : Fin c.residueWidth → Bool) : ZMod c.q :=
  (bitsNat bits : ZMod c.q)

/-- Lexicographic combinatorial unranking, zero branch before one branch.
Out-of-range arguments also terminate; only the valid rank theorem is used. -/
def unrank : (m : Nat) → Nat → Nat → (Fin m → Bool)
  | 0, _, _ => Fin.elim0
  | m + 1, h, r =>
    if h = 0 then Fin.cases false (unrank m 0 r)
    else if r < m.choose h then Fin.cases false (unrank m h r)
    else Fin.cases true (unrank m (h - 1) (r - m.choose h))

def weight {m : Nat} (x : Fin m → Bool) : Nat := ∑ i, if x i then 1 else 0

theorem unrank_weight (m h r : Nat) (hh : h ≤ m) (hr : r < m.choose h) :
    weight (unrank m h r) = h := by
  induction m generalizing h r with
  | zero =>
    have he : h = 0 := by omega
    subst h
    simp [weight]
  | succ m ih =>
    by_cases hz : h = 0
    · subst h
      simp only [unrank, ↓reduceIte, weight, Fin.sum_univ_succ, Fin.cases_zero,
        Bool.false_eq_true, ↓reduceIte, Fin.cases_succ, zero_add]
      exact ih 0 r (by omega) (by simpa using hr)
    · by_cases hb : r < m.choose h
      · simp only [unrank, hz, ↓reduceIte, hb, weight, Fin.sum_univ_succ,
          Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, Fin.cases_succ, zero_add]
        have hm : h ≤ m := by
          exact Nat.le_of_not_gt (fun hgt => by
            rw [Nat.choose_eq_zero_of_lt hgt] at hb
            omega)
        exact ih h r hm hb
      · simp only [unrank, hz, ↓reduceIte, hb, weight, Fin.sum_univ_succ,
          Fin.cases_zero, ↓reduceIte, Fin.cases_succ]
        have he : h - 1 + 1 = h := by omega
        have hc : (m + 1).choose h = m.choose (h - 1) + m.choose h := by
          conv_lhs => rw [← he, Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one, he]
        have hr' : r - m.choose h < m.choose (h - 1) := by omega
        have hi := ih (h - 1) (r - m.choose h) (by omega) hr'
        unfold weight at hi
        omega

abbrev KeyTape (c : Config) :=
  (Fin c.n → Fin c.m → Fin c.residueWidth → Bool) × (Fin c.rankWidth → Bool)

def sampleA (c : Config) (tape : KeyTape c) : Matrix (Fin c.n) (Fin c.m) (ZMod c.q) :=
  fun i j => residue c (tape.1 i j)

def sampleX (c : Config) (tape : KeyTape c) : Fin c.m → Bool :=
  unrank c.m c.h (bitsNat tape.2 % c.m.choose c.h)

theorem sampleX_weight (c : Config) (tape : KeyTape c) : weight (sampleX c tape) = c.h :=
  unrank_weight _ _ _ (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.choose_pos (Nat.div_le_self _ _)))

def bitScalar (c : Config) (b : Bool) : ZMod c.q := if b then 1 else 0

theorem sum_bitScalar (c : Config) (x : Fin c.m → Bool) :
    (∑ i, bitScalar c (x i)) = (weight x : ZMod c.q) := by
  simp [weight, bitScalar]

/-- Exactly (A,a_L,G,t_G). Its type is finite for every supplied numerical config. -/
abbrev PublicKey (c : Config) :=
  (Matrix (Fin c.n) (Fin c.m) (ZMod c.q) × (Fin c.n → ZMod c.q)) ×
  (Matrix (Fin c.n) (Fin c.k) (ZMod c.q) × (Fin c.n → ZMod c.q))

abbrev SecretKey (c : Config) := (Fin c.m → Bool) × (Fin c.k → Int)

def keyGen (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) (tape : KeyTape c) : PublicKey c × (Fin c.m → Bool) :=
  let A := sampleA c tape
  let x := sampleX c tape
  (((A, A.mulVec (fun j => bitScalar c (x j))), (G, t)), x)

noncomputable def fullKeyLaw (c : Config)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) :
    FiniteRealLaw (PublicKey c × (Fin c.m → Bool)) :=
  (uniform (KeyTape c)).map (keyGen c G t)

noncomputable def publicKeyLaw (c : Config)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) :
    FiniteRealLaw (PublicKey c) := (fullKeyLaw c G t).map Prod.fst

theorem publicKeyLaw_all_tapes (c : Config)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q)
    (test : PublicKey c → ℝ) :
    (publicKeyLaw c G t).expect test =
      (uniform (KeyTape c)).expect (fun tape => test (keyGen c G t tape).1) := by
  simp only [publicKeyLaw, fullKeyLaw, expect_map]

/-- Public generation receives no planted point. This is literal kernel equality. -/
theorem publicKeyLaw_point_independent (c : Config) {Point : Type*}
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q)
    (p p' : Point) :
    (fun _ : Point => publicKeyLaw c G t) p = (fun _ : Point => publicKeyLaw c G t) p' := rfl

/-- The original block row order: A rows, weight row, G rows. -/
abbrev Row (c : Config) := (Fin c.n ⊕ Unit) ⊕ Fin c.n
abbrev Column (c : Config) := Fin c.m ⊕ Fin c.k

def matrix (c : Config) (pk : PublicKey c) : Matrix (Row c) (Column c) (ZMod c.q)
  | .inl (.inl i), .inl j => pk.1.1 i j
  | .inl (.inl _), .inr _ => 0
  | .inl (.inr _), .inl _ => 1
  | .inl (.inr _), .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr i, .inr j => pk.2.1 i j

def target (c : Config) (pk : PublicKey c) : Row c → ZMod c.q :=
  Sum.elim (Sum.elim pk.1.2 (fun _ => (c.h : ZMod c.q))) pk.2.2

def secretVector (c : Config) (sk : SecretKey c) : Column c → ZMod c.q :=
  Sum.elim (fun i => bitScalar c (sk.1 i)) (fun i => (sk.2 i : ZMod c.q))

def ValidKey (c : Config) (pk : PublicKey c) (sk : SecretKey c) : Prop :=
  pk.1.1.mulVec (fun i => bitScalar c (sk.1 i)) = pk.1.2 ∧
  weight sk.1 = c.h ∧ pk.2.1.mulVec (fun i => (sk.2 i : ZMod c.q)) = pk.2.2

theorem keyGen_valid (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) (tape : KeyTape c) (z : Fin c.k → Int)
    (hz : G.mulVec (fun i => (z i : ZMod c.q)) = t) :
    ValidKey c (keyGen c G t tape).1 ((keyGen c G t tape).2, z) :=
  ⟨rfl, sampleX_weight c tape, hz⟩

/-- Exact Mv=u for every valid key, including every honest key tape. -/
theorem matrix_secret_eq (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) : (matrix c pk).mulVec (secretVector c sk) = target c pk := by
  funext i
  rcases i with (i | i) | i
  · simpa [Matrix.mulVec, dotProduct, matrix, secretVector, target,
      Fintype.sum_sum_type] using congrFun hk.1 i
  · simp [Matrix.mulVec, dotProduct, matrix, secretVector, target,
      Fintype.sum_sum_type, sum_bitScalar, hk.2.1]
  · simpa [Matrix.mulVec, dotProduct, matrix, secretVector, target,
      Fintype.sum_sum_type] using congrFun hk.2.2 i

abbrev Randomness (c : Config) :=
  ((Fin c.n → ZMod c.q) × ZMod c.q × (Fin c.n → ZMod c.q)) ×
  ((Fin c.m → Int) × (Fin c.k → Int) × Int)

abbrev Ciphertext (c : Config) :=
  ((Fin c.m → ZMod c.q) × (Fin c.k → ZMod c.q)) × ZMod c.q

/-- The actual modular c1,c2 formula of original §4.3. -/
def encrypt (c : Config) (pk : PublicKey c) (b : Bool) (r : Randomness c) : Ciphertext c :=
  (((pk.1.1.transpose.mulVec r.1.1 + (fun _ => r.1.2.1)) +
      (fun i => (r.2.1 i : ZMod c.q)),
    pk.2.1.transpose.mulVec r.1.2.2 + (fun i => (r.2.2.1 i : ZMod c.q))),
   dotProduct pk.1.2 r.1.1 + (c.h : ZMod c.q) * r.1.2.1 +
     dotProduct pk.2.2 r.1.2.2 + (r.2.2.2 : ZMod c.q) +
     (c.delta : ZMod c.q) * bitScalar c b)

def residual (c : Config) (sk : SecretKey c) (ct : Ciphertext c) : ZMod c.q :=
  ct.2 - dotProduct (fun i => bitScalar c (sk.1 i)) ct.1.1 -
    dotProduct (fun i => (sk.2 i : ZMod c.q)) ct.1.2

theorem dotProduct_constant {ι : Type*} [Fintype ι] (c : Config)
    (x : ι → ZMod c.q) (r : ZMod c.q) :
    dotProduct x (fun _ => r) = (∑ i, x i) * r := by
  simp [dotProduct, Finset.sum_mul]

/-- All matrix masks cancel algebraically. No probabilistic correctness is assumed. -/
theorem encryption_residual (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (b : Bool) (r : Randomness c) :
    residual c sk (encrypt c pk b r) =
      (c.delta : ZMod c.q) * bitScalar c b + (r.2.2.2 : ZMod c.q) -
        dotProduct (fun i => bitScalar c (sk.1 i)) (fun i => (r.2.1 i : ZMod c.q)) -
        dotProduct (fun i => (sk.2 i : ZMod c.q)) (fun i => (r.2.2.1 i : ZMod c.q)) := by
  simp only [residual, encrypt, dotProduct_add, dotProduct_mulVec, vecMul_transpose,
    hk.1, hk.2.2, dotProduct_constant, sum_bitScalar, hk.2.1]
  ring

/-- Circular distance between residues, computed with canonical representatives. -/
def circularDistance (c : Config) (x y : ZMod c.q) : Nat :=
  min (x - y).val (y - x).val

/-- Nearest of centers 0 and Δ; an exact tie is resolved to zero. -/
def decrypt (c : Config) (sk : SecretKey c) (ct : Ciphertext c) : Bool :=
  decide (circularDistance c (residual c sk ct) (c.delta : ZMod c.q) <
    circularDistance c (residual c sk ct) 0)

end NuSeal.InnerMatrixScheme
