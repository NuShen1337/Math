import Theoretical.Events

/-! # Systems with conjugacy relations

The two reductions follow the sign relations of Slofstra and Ganz,
sections 10.1 and 10.2. We do not need to impose cross-commutations
between distinct split variables. We use them only in the explicit lift.
-/

noncomputable section
namespace TreeRank
open Matrix

universe u
variable {X Y I J : Type} {A : Type*} [Ring A]

structure Exact [TwoUnit A] (S : Script X I) (Z : X → A) : Prop where
  sq : ∀ x, Z x * Z x = 1
  valid : ∀ i, Valid Z (S.gate i)
  full : pos (Z (S.branch true)) + pos (Z (S.branch false)) = 1

structure Realized [TwoUnit A] (S : System X I J) (Z : X → A) : Prop
    extends Exact S.toScript Z where
  conj : ∀ j, Conj Z (S.rel j)

theorem cancelL {x : A} (h : x * x = 1) (y : A) : x * (x * y) = y := by
  rw [← mul_assoc, h, one_mul]

theorem cancelR {x : A} (h : x * x = 1) (y : A) : y * x * x = y := by
  rw [mul_assoc, h, mul_one]

theorem conj_square {x y : A} (hx : x * x = 1) (hy : y * y = 1) :
    x * y * x * (x * y * x) = 1 := by
  simp only [mul_assoc, cancelL hx, cancelL hy, hx]

theorem prod_swap {x y z : A} (hx : x * x = 1) (h : x * y = z) : x * z = y := by
  rw [← h, cancelL hx]

theorem six_force {i j k a b c d e f g : A}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (he : e * e = 1) (hf : f * f = 1)
    (h₀ : i * a = b) (h₁ : j * b = c) (h₂ : c * d = e)
    (h₃ : i * e = f) (h₄ : k * f = g) (h₅ : a * d = g)
    (ci : Commute i a) (cj : Commute j b) (ce : Commute i e) :
    i * j * i = k := by
  have h₀' : a * b = i := by rw [← h₀, ci.eq, cancelL ha]
  have h₁' : b * c = j := by rw [← h₁, cj.eq, cancelL hb]
  have h₃' : e * f = i := by
    rw [← h₃, ce.eq, cancelL he]
  calc
    i * j * i = (a * b) * (b * c) * (e * f) := by rw [h₀', h₁', h₃']
    _ = a * (c * e) * f := by simp only [mul_assoc, cancelL hb]
    _ = g * f := by rw [prod_swap hc h₂, h₅]
    _ = k := by rw [← h₄, cancelR hf]

theorem six_decode [TwoUnit A] {S : System X I J} {Z : Aux X J → A}
    (h : Exact (Six.six S) Z) : Realized S (fun i => Z (Six.old i)) := by
  refine ⟨⟨fun _ => h.sq _, fun i => h.valid (.inl i), h.full⟩, ?_⟩
  intro j
  have ht (k : Fin 6) := h.valid (.inr (j,k))
  exact six_force (h.sq (Six.u j 0)) (h.sq (Six.u j 1)) (h.sq (Six.u j 2))
    (h.sq (Six.u j 4)) (h.sq (Six.u j 5)) (ht 0).2 (ht 1).2 (ht 2).2 (ht 3).2
    (ht 4).2 (ht 5).2 (ht 0).1 (ht 1).1 (ht 3).1

theorem conj_twice {g y z : A} (hg : g * g = 1) (h : g * y * g = z) :
    g * z * g = y := by
  rw [← h, ← mul_assoc, ← mul_assoc, hg, one_mul, cancelR hg]

theorem split_force {g w y z v t a b c : A} (hg : g * g = 1) (hw : w * w = 1)
    (ha : g * w = a) (hb : y * z = b) (hc : v * t = c)
    (cg : Commute g w) (cs : Commute g c) (ct : Commute v t)
    (hy : g * y * g = z) (hv : g * v * g = t) (hr : w * y * w = t) :
    a * b * a = c := by
  have hz : w * z * w = v := by
    calc
      _ = g * (w * y * w) * g := by
        rw [← hy, ← mul_assoc w, ← mul_assoc w, ← cg.eq, mul_assoc _ g w, cg.eq]
        simp only [mul_assoc]
        exact cg.symm.left_comm _
      _ = v := by rw [hr, conj_twice hg hv]
  have hbc : w * b * w = c := by
    calc
      _ = (w * y * w) * (w * z * w) := by rw [← hb]; simp only [mul_assoc, cancelL hw]
      _ = c := by rw [hr, hz, ← ct.eq, hc]
  calc
    a * b * a = g * (w * b * w) * g := by
      rw [← ha]
      simp only [mul_assoc, cg.eq]
      exact cg.symm.left_comm _
    _ = c := by rw [hbc, cs.eq, cancelR hg]

theorem split_decode [TwoUnit A] {S : System X I J} {Z : Split X → A}
    (h : Realized (Split.split S) Z) : Realized S (fun i => Z (Split.old i)) := by
  refine ⟨⟨fun _ => h.sq _, fun i => h.valid (.inl i), h.full⟩, ?_⟩
  intro j
  have ht (x : X) (b : Bool) : Valid Z (Split.equation x b) := h.valid (.inr (x,b))
  have hg (x : X) : Commute (Z Split.g) (Z (Split.old x)) := by
    have he : Z Split.g * Z (Split.w x) = Z (Split.old x) := (ht x false).2
    rw [← he]
    exact (Commute.refl _).mul_right (ht x false).1
  have hy (x : X) : Z Split.g * Z (Split.y x) * Z Split.g = Z (Split.z x) :=
    h.conj (.inl x)
  exact split_force (h.sq Split.g) (h.sq (Split.w (S.rel j).a)) (ht (S.rel j).a false).2
    (ht (S.rel j).b true).2 (ht (S.rel j).c true).2 (ht (S.rel j).a false).1
    (hg (S.rel j).c) (ht (S.rel j).c true).1 (hy (S.rel j).b) (hy (S.rel j).c)
    (h.conj (.inr j))

theorem System.recover [TwoUnit A] {S : System X I J} {Z : Signals X J → A}
    (h : Exact S.compile Z) : ∃ Z' : X → A, Realized S Z' :=
  ⟨_, split_decode (six_decode h)⟩

end TreeRank
end

/-! # Two exact dilations of sign systems

The seven auxiliary matrices in the second dilation are the ones in
Ganz, Lemma 10.2. All calculations include the adjoint conditions.
-/

noncomputable section
namespace TreeRank
open Matrix

universe u
variable {X I J T : Type} {K : Type u} [Field K] [StarRing K] [NeZero (2 : K)]
    [DecidableEq T] [Fintype T]

structure Witness (S : Script X I) (Z : X → Mat K T) (d : ℕ) : Prop
    extends SymSolution S Z where
  loss : (pos (Z (S.branch true)) + pos (Z (S.branch false))).rank + d = Fintype.card T

structure ConjWitness (S : System X I J) (Z : X → Mat K T) (d : ℕ) : Prop
    extends Witness S.toScript Z d where
  conj : ∀ j, Conj Z (S.rel j)

omit [StarRing K] in
private theorem dup_valid {Z : X → Mat K T} {g : Gate X} (h : Valid Z g) :
    Valid (fun i => block (Z i) (Z i)) g := h.map (duplicate K T)

omit [StarRing K] in
private theorem dup_disj {a b : Mat K T} (h : pos a * pos b = 0) :
    pos (block a a) * pos (block b b) = 0 := by rw [pos_block, pos_block, block_mul, h, block_zero]

omit [StarRing K] in
private theorem dup_loss {a b : Mat K T} {d : ℕ} (h : (pos a + pos b).rank + d = Fintype.card T) :
    (pos (block a a) + pos (block b b)).rank + 2 * d = Fintype.card (T ⊕ T) := by
  rw [pos_block, pos_block, block_add, rank_block, Fintype.card_sum]
  omega

namespace Split

def lift (Z : X → Mat K T) : Split X → Mat K (T ⊕ T)
  | .inl x => block (Z x) (Z x)
  | .inr (.inl x) => block (Z x) 1
  | .inr (.inr (.inl x)) => block 1 (Z x)
  | .inr (.inr (.inr (.inl x))) => off (Z x) (Z x)
  | .inr (.inr (.inr (.inr _))) => off 1 1

variable {S : System X I J} {Z : X → Mat K T} {d : ℕ}

theorem lift_sq (h : ConjWitness S Z d) : ∀ x, lift Z x * lift Z x = 1 := by
  rintro (x | x | x | x | _) <;> simp [lift, h.sq]

theorem lift_symm (h : ConjWitness S Z d) : ∀ x, star (lift Z x) = lift Z x := by
  have hs (x) : (Z x)ᴴ = Z x := h.symm x
  rintro (x | x | x | x | _) <;> simp [star_eq_conjTranspose, lift, hs]

theorem witness (h : ConjWitness S Z d) : ConjWitness (split S) (lift Z) (2 * d) := by
  refine ⟨⟨⟨⟨lift_sq h, ?_, fun b => dup_disj (h.disj b)⟩, lift_symm h⟩, dup_loss h.loss⟩, ?_⟩
  · rintro (i | ⟨x,b⟩)
    · exact dup_valid (h.valid i)
    · cases b
      · exact prod_valid (lift_sq h) g (w x) (old x) (by simp [g,w,old,lift])
      · exact prod_valid (lift_sq h) (y x) (z x) (old x) (by simp [y,z,old,lift])
  · rintro (x | j)
    · change off (1 : Mat K T) 1 * block (Z x) 1 * off 1 1 = block 1 (Z x)
      simp
    · have ht := h.conj j
      unfold Conj at ht
      change off (Z (S.rel j).a) (Z (S.rel j).a) * block (Z (S.rel j).b) 1 *
        off (Z (S.rel j).a) (Z (S.rel j).a) = block 1 (Z (S.rel j).c)
      simp [ht, h.sq]

omit [StarRing K] [NeZero (2 : K)] in
theorem lift_comm (S : System X I J) (Z : X → Mat K T) (j : X ⊕ J) :
    Commute (lift Z ((split S).rel j).b) (lift Z ((split S).rel j).c) := by
  cases j <;> simp [Commute, SemiconjBy, split, y, z, lift]

end Split

namespace Six

def aux (i j k : Mat K T) : Fin 7 → Mat K (T ⊕ T)
  | 0 => off i i
  | 1 => off 1 1
  | 2 => off j j
  | 3 => off (j * i) (i * j)
  | 4 => block (j * i * j) i
  | 5 => block (j * k) 1
  | 6 => block j k

def lift (S : System X I J) (Z : X → Mat K T) : Aux X J → Mat K (T ⊕ T)
  | .inl x => block (Z x) (Z x)
  | .inr (r,n) => aux (Z (S.rel r).a) (Z (S.rel r).b) (Z (S.rel r).c) n

omit [StarRing K] [NeZero (2 : K)] in
theorem aux_sq {i j k : Mat K T} (hi : i * i = 1) (hj : j * j = 1) (hk : k * k = 1)
    (hc : Commute j k) (n : Fin 7) : aux i j k n * aux i j k n = 1 := by
  have ht : j * k * (j * k) = 1 := by
    rw [mul_assoc, hc.symm.left_comm, hk, mul_one, hj]
  fin_cases n <;>
    simp [aux, hi, hj, hk, ht, mul_assoc, cancelL hi, cancelL hj]

omit [NeZero (2 : K)] in
theorem aux_symm {i j k : Mat K T} (hi : iᴴ = i) (hj : jᴴ = j) (hk : kᴴ = k)
    (hc : Commute j k) (n : Fin 7) : (aux i j k n)ᴴ = aux i j k n := by
  fin_cases n <;> simp [aux, hi,hj,hk, hc.eq, mul_assoc]

variable {S : System X I J} {Z : X → Mat K T} {d : ℕ}

theorem lift_sq (h : ConjWitness S Z d)
    (hc : ∀ j, Commute (Z (S.rel j).b) (Z (S.rel j).c)) : ∀ x, lift S Z x * lift S Z x = 1 := by
  rintro (x | ⟨j,n⟩)
  · simp [lift, h.sq]
  · exact aux_sq (h.sq _) (h.sq _) (h.sq _) (hc j) n

theorem lift_symm (h : ConjWitness S Z d)
    (hc : ∀ j, Commute (Z (S.rel j).b) (Z (S.rel j).c)) : ∀ x, star (lift S Z x) = lift S Z x := by
  rintro (x | ⟨j,n⟩)
  · change (block (Z x) (Z x))ᴴ = _
    rw [block_star, show (Z x)ᴴ = Z x from h.symm x]
    rfl
  · exact aux_symm (h.symm _) (h.symm _) (h.symm _) (hc j) n

theorem extra (h : ConjWitness S Z d)
    (hc : ∀ j, Commute (Z (S.rel j).b) (Z (S.rel j).c)) (j : J) (n : Fin 6) :
    Valid (lift S Z) (equation (S.rel j) j n) := by
  have hr := h.conj j
  unfold Conj at hr
  have hm := (hc j).eq
  have ht : Z (S.rel j).c * (Z (S.rel j).b * Z (S.rel j).c) = Z (S.rel j).b := by
    rw [hm, cancelL (h.sq _)]
  fin_cases n <;> apply prod_valid (lift_sq h hc) <;>
    simp [lift, old, u, aux, h.sq, ← mul_assoc, hr, hm.symm, ht]

theorem witness (h : ConjWitness S Z d)
    (hc : ∀ j, Commute (Z (S.rel j).b) (Z (S.rel j).c)) : Witness (six S) (lift S Z) (2 * d) := by
  refine ⟨⟨⟨lift_sq h hc, ?_, fun b => dup_disj (h.disj b)⟩, lift_symm h hc⟩, dup_loss h.loss⟩
  rintro (i | ⟨j,n⟩)
  · exact dup_valid (h.valid i)
  · exact extra h hc j n

end Six

theorem compile_witness {S : System X I J} {Z : X → Mat K T} {d : ℕ}
    (h : ConjWitness S Z d) :
    ∃ Z' : Signals X J → Mat K ((T ⊕ T) ⊕ (T ⊕ T)), Witness S.compile Z' (2 * (2 * d)) :=
  ⟨_, Six.witness (Split.witness h) (Split.lift_comm S Z)⟩

end TreeRank
end
