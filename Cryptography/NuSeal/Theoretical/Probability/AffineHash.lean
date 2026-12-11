import Theoretical.Probability.Isolation
import MathlibImports

open scoped BigOperators

namespace NuSeal
namespace FiniteRealLaw

/-- A surjective homomorphism of finite additive groups maps the entire uniform
law to the entire uniform law. Translation gives equal weights to all fibers. -/
theorem uniform_map_surjective_addHom {A B : Type*}
    [Fintype A] [Fintype B] [AddGroup A] [AddGroup B]
    (f : A →+ B) (hs : Function.Surjective f) :
    (uniform A).map f = uniform B := by
  classical
  let μ := (uniform A).map f
  have hw : ∀ b : B, μ.weight b = μ.weight 0 := by
    intro b
    obtain ⟨a, ha⟩ := hs b
    change (∑ x : A, if f x = b then (Fintype.card A : ℝ)⁻¹ else 0) =
      ∑ x : A, if f x = 0 then (Fintype.card A : ℝ)⁻¹ else 0
    symm
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro x
    simp [ha]
  have ht : (Fintype.card B : ℝ) * μ.weight 0 = 1 := by
    calc
      (Fintype.card B : ℝ) * μ.weight 0 = ∑ b : B, μ.weight 0 := by simp
      _ = ∑ b : B, μ.weight b := by simp_rw [hw]
      _ = 1 := μ.total
  have hc : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply ext_weights
  funext b
  change μ.weight b = (Fintype.card B : ℝ)⁻¹
  rw [hw]
  apply (mul_left_cancel₀ hc)
  rw [ht, mul_inv_cancel₀ hc]

end FiniteRealLaw

/-- A binary word represented over the actual two-element field. -/
abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2

/-- The random tape consists of exactly a `j` by `n` binary matrix and a
`j`-bit offset. It is not a table of values at every possible input word. -/
abbrev AffineHashTape (n j : ℕ) := (Fin j → Fin n → ZMod 2) × BinaryWord j

/-- The executable binary affine hash `h_(A,b)(x) = A x + b`. -/
def affineHash {n j : ℕ} (t : AffineHashTape n j) (x : BinaryWord n) : BinaryWord j :=
  fun r => (∑ k, t.1 r k * x k) + t.2 r

/-- Evaluation at a fixed input is an additive homomorphism in the random tape. -/
def affineHashHom {n j : ℕ} (x : BinaryWord n) :
    AffineHashTape n j →+ BinaryWord j where
  toFun t := affineHash t x
  map_zero' := by ext r; simp [affineHash]
  map_add' t s := by
    ext r
    simp [affineHash, add_mul, Finset.sum_add_distrib]
    ring

/-- A zero matrix and the desired offset realize every single output. -/
theorem affineHashHom_surjective {n j : ℕ} (x : BinaryWord n) :
    Function.Surjective (affineHashHom (j := j) x) := by
  intro u
  refine ⟨(0, u), ?_⟩
  ext r
  simp [affineHashHom, affineHash]

/-- Joint evaluation of two fixed inputs, still linear in the sampled tape. -/
def affineHashPairHom {n j : ℕ} (x y : BinaryWord n) :
    AffineHashTape n j →+ BinaryWord j × BinaryWord j :=
  (affineHashHom x).prod (affineHashHom y)

/-- A differing input coordinate supplies a pivot. Solving that coefficient
and then the offset realizes any prescribed pair of output words. -/
theorem affineHashPairHom_surjective {n j : ℕ} (x y : BinaryWord n)
    (hxy : x ≠ y) : Function.Surjective (affineHashPairHom (j := j) x y) := by
  classical
  have hp : ∃ p, x p ≠ y p := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨p, hp⟩ := hp
  intro uv
  let c : BinaryWord j := fun r => (uv.1 r - uv.2 r) / (x p - y p)
  let A : Fin j → Fin n → ZMod 2 := fun r k => if k = p then c r else 0
  let b : BinaryWord j := fun r => uv.1 r - c r * x p
  refine ⟨(A, b), ?_⟩
  apply Prod.ext <;> ext r
  · simp [affineHashPairHom, affineHashHom, affineHash, A, b]
  · simp only [affineHashPairHom, AddMonoidHom.prod_apply, affineHashHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, affineHash]
    simp only [A, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, b]
    dsimp [c]
    have hp' : x p - y p ≠ 0 := sub_ne_zero.mpr hp
    field_simp
    ring

/-- Exact single-output uniformity for the uniform matrix and uniform offset. -/
theorem affineHash_uniform {n j : ℕ} (x : BinaryWord n) :
    (FiniteRealLaw.uniform (AffineHashTape n j)).map (fun t => affineHash t x) =
      FiniteRealLaw.uniform (BinaryWord j) :=
  FiniteRealLaw.uniform_map_surjective_addHom (affineHashHom x)
    (affineHashHom_surjective x)

/-- Exact pairwise independence, stated as equality of the full joint output
law with the uniform law on pairs. The hypothesis concerns only distinct inputs. -/
theorem affineHash_pair_uniform {n j : ℕ} (x y : BinaryWord n) (hxy : x ≠ y) :
    (FiniteRealLaw.uniform (AffineHashTape n j)).map
      (fun t => (affineHash t x, affineHash t y)) =
        FiniteRealLaw.uniform (BinaryWord j × BinaryWord j) :=
  FiniteRealLaw.uniform_map_surjective_addHom (affineHashPairHom x y)
    (affineHashPairHom_surjective x y hxy)

/-- Every binary word length has the expected cardinality. -/
@[simp] theorem card_binaryWord (j : ℕ) : Fintype.card (BinaryWord j) = 2 ^ j := by
  simp [BinaryWord, ZMod.card]

/-- The tape contains exactly `j * (n + 1)` independently uniform binary
coordinates: `j * n` matrix bits and `j` offset bits. -/
theorem card_affineHashTape (n j : ℕ) :
    Fintype.card (AffineHashTape n j) = 2 ^ (j * (n + 1)) := by
  simp [AffineHashTape, ZMod.card, ← pow_mul, ← pow_add]
  congr 1
  exact Nat.mul_comm n j

/-- Probability of one point under a uniform finite law. -/
theorem uniform_point_probability {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    (FiniteRealLaw.uniform A).prob (fun x => x = a) = (Fintype.card A : ℝ)⁻¹ := by
  classical
  simp [FiniteRealLaw.prob, FiniteRealLaw.expect, FiniteRealLaw.indicator,
    FiniteRealLaw.uniform]

/-- Exact probability that a prescribed input is retained by `j` affine rows. -/
theorem affineHash_retention_prob {n j : ℕ} (x : BinaryWord n) :
    (FiniteRealLaw.uniform (AffineHashTape n j)).prob
      (fun t => affineHash t x = 0) = (1 / 2 : ℝ) ^ j := by
  rw [← FiniteRealLaw.prob_map _ (fun t => affineHash t x) (fun z => z = 0),
    affineHash_uniform, uniform_point_probability]
  simp [inv_pow, one_div]

/-- Exact simultaneous retention for two distinct inputs, derived from the
full joint uniformity theorem, not assumed as pairwise independence. -/
theorem affineHash_pair_retention_prob {n j : ℕ} (x y : BinaryWord n) (hxy : x ≠ y) :
    (FiniteRealLaw.uniform (AffineHashTape n j)).prob
      (fun t => affineHash t x = 0 ∧ affineHash t y = 0) = (1 / 2 : ℝ) ^ (2 * j) := by
  have he : (fun t : AffineHashTape n j => affineHash t x = 0 ∧ affineHash t y = 0) =
      (fun t => (affineHash t x, affineHash t y) = (0, 0)) := by
    funext t
    simp
  rw [he, ← FiniteRealLaw.prob_map _ (fun t => (affineHash t x, affineHash t y))
    (fun z => z = (0, 0)), affineHash_pair_uniform x y hxy,
    uniform_point_probability]
  simp [Fintype.card_prod, ← pow_add, ← two_mul, inv_pow, one_div]

/-- Restriction to the first `j` rows leaves the original full tape untouched. -/
def affineHashTapePrefix {n L : ℕ} (j : ℕ) (hj : j ≤ L)
    (t : AffineHashTape n L) : AffineHashTape n j :=
  (fun r => t.1 (Fin.castLE hj r), fun r => t.2 (Fin.castLE hj r))

/-- Prefix projection is additive in the complete matrix-and-offset tape. -/
def affineHashTapePrefixHom {n L : ℕ} (j : ℕ) (hj : j ≤ L) :
    AffineHashTape n L →+ AffineHashTape n j where
  toFun := affineHashTapePrefix j hj
  map_zero' := rfl
  map_add' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every prefix extends to a full-length tape, for example by zero padding. -/
theorem affineHashTapePrefixHom_surjective {n L : ℕ} (j : ℕ) (hj : j ≤ L) :
    Function.Surjective (affineHashTapePrefixHom (n := n) j hj) := by
  intro t
  let A : Fin L → Fin n → ZMod 2 := fun r =>
    if h : r.val < j then t.1 ⟨r.val, h⟩ else 0
  let b : BinaryWord L := fun r => if h : r.val < j then t.2 ⟨r.val, h⟩ else 0
  refine ⟨(A, b), ?_⟩
  apply Prod.ext
  · funext r k
    simp [affineHashTapePrefixHom, affineHashTapePrefix, A]
  · funext r
    simp [affineHashTapePrefixHom, affineHashTapePrefix, b]

/-- The first rows of a full uniform tape are exactly uniformly distributed.
No unused row is discarded from the sampling experiment or conditioned on. -/
theorem affineHashTapePrefix_uniform {n L : ℕ} (j : ℕ) (hj : j ≤ L) :
    (FiniteRealLaw.uniform (AffineHashTape n L)).map (affineHashTapePrefix j hj) =
      FiniteRealLaw.uniform (AffineHashTape n j) :=
  FiniteRealLaw.uniform_map_surjective_addHom (affineHashTapePrefixHom j hj)
    (affineHashTapePrefixHom_surjective j hj)

/-- The source's fixed-length affine hash experiment uses a selected row prefix. -/
def affineHashPrefix {n L : ℕ} (j : ℕ) (hj : j ≤ L)
    (t : AffineHashTape n L) (x : BinaryWord n) : BinaryWord j :=
  affineHash (affineHashTapePrefix j hj t) x

/-- Exact single-input retention while sampling the complete fixed-length tape. -/
theorem affineHashPrefix_retention_prob {n L : ℕ} (j : ℕ) (hj : j ≤ L)
    (x : BinaryWord n) :
    (FiniteRealLaw.uniform (AffineHashTape n L)).prob
      (fun t => affineHashPrefix j hj t x = 0) = (1 / 2 : ℝ) ^ j := by
  unfold affineHashPrefix
  rw [← FiniteRealLaw.prob_map _ (affineHashTapePrefix j hj)
    (fun t => affineHash t x = 0), affineHashTapePrefix_uniform]
  exact affineHash_retention_prob x

/-- Exact two-input retention on the same complete tape; menu slots therefore
need no change of sample space and no conditioning on unused random bits. -/
theorem affineHashPrefix_pair_retention_prob {n L : ℕ} (j : ℕ) (hj : j ≤ L)
    (x y : BinaryWord n) (hxy : x ≠ y) :
    (FiniteRealLaw.uniform (AffineHashTape n L)).prob
      (fun t => affineHashPrefix j hj t x = 0 ∧ affineHashPrefix j hj t y = 0) =
        (1 / 2 : ℝ) ^ (2 * j) := by
  unfold affineHashPrefix
  rw [← FiniteRealLaw.prob_map _ (affineHashTapePrefix j hj)
    (fun t => affineHash t x = 0 ∧ affineHash t y = 0), affineHashTapePrefix_uniform]
  exact affineHash_pair_retention_prob x y hxy

end NuSeal
