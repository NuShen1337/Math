import Theoretical.Conjugacy

/-! # A finite-dimensional obstruction to the binary shift

The commutation relation is needed only after right multiplication by Q.
The powers of T need not be idempotents or partial isometries.
-/

noncomputable section
namespace TreeRank
open Module LinearMap Submodule

variable {A : Type*} [Ring A]

structure Shift (T Q V W : A) (U L R : Bool → A) : Prop where
  right : T * W = Q
  left : Q * V = T
  supp : Q * T = T
  inv : ∀ b, L b * U b = 1
  branch : ∀ b, U b * Q * L b = R b
  intertwine : ∀ b, T * U b * Q = U b * T * Q
  full : R true + R false = 1

namespace Shift
variable {T Q V W : A} {U L R : Bool → A}

theorem qsq (h : Shift T Q V W U L R) : Q * Q = Q := by
  calc
    Q * Q = Q * (T * W) := by rw [h.right]
    _ = Q := by rw [← mul_assoc, h.supp, h.right]

theorem covered (h : Shift T Q V W U L R) (n : ℕ) : Q * (T ^ n * Q) = T ^ n * Q := by
  cases n with
  | zero => simp [h.qsq]
  | succ n => rw [pow_succ', ← mul_assoc, ← mul_assoc, h.supp]

theorem power (h : Shift T Q V W U L R) (n : ℕ) (b : Bool) :
    T ^ n * U b * Q = U b * (T ^ n * Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc T, mul_assoc T, ih, ← mul_assoc, mul_assoc T (T ^ n)]
    calc
      _ = T * U b * Q * (T ^ n * Q) := by rw [mul_assoc _ Q, h.covered]
      _ = _ := by rw [h.intertwine, mul_assoc _ Q, h.covered, mul_assoc]

theorem image (h : Shift T Q V W U L R) (n : ℕ) (b : Bool) :
    T ^ n * R b = U b * (T ^ n * Q) * L b := by
  rw [← h.branch, ← mul_assoc, ← mul_assoc, h.power]

theorem stable (h : Shift T Q V W U L R) (n : ℕ) (b : Bool) :
    R b * (T ^ n * R b) = T ^ n * R b := by
  rw [h.image, ← h.branch, ← mul_assoc, ← mul_assoc, mul_assoc _ (L b),
    h.inv, mul_one, mul_assoc (U b) Q, h.covered]

theorem image_upper (h : Shift T Q V W U L R) (n : ℕ) (b : Bool) :
    T ^ n * R b = U b * T ^ (n+1) * (W * L b) := by
  rw [h.image, pow_succ]
  simp only [mul_assoc, h.right, ← mul_assoc T W]

theorem image_lower (h : Shift T Q V W U L R) (n : ℕ) (b : Bool) :
    L b * (T ^ n * R b) * (U b * V) = T ^ (n+1) := by
  have hu (x) : L b * (U b * x) = x := by rw [← mul_assoc, h.inv, one_mul]
  rw [h.image, pow_succ]
  simp only [mul_assoc, hu, h.left]

end Shift

section Dimension
universe u v
variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

def dim (P : End K E) := finrank K ↥(range P)

theorem dim_mul_left (X Y : End K E) : dim (X * Y) ≤ dim Y := by
  change finrank K ↥(range (X.comp Y)) ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem dim_mul_right (X Y : End K E) : dim (X * Y) ≤ dim X :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range Y X)

theorem dim_sandwich (X Y Z : End K E) : dim (X * Y * Z) ≤ dim Y :=
  (dim_mul_right _ _).trans (dim_mul_left _ _)

theorem dim_split {X P Q : End K E} (h : P + Q = 1)
    (hp : P * (X * P) = X * P) (hq : Q * (X * Q) = X * Q) :
    dim X = dim (X * P) + dim (X * Q) := by
  have hz : P * (X * Q) = 0 := by
    have hh := congrArg (fun a => a * (X * Q)) h
    simp only [add_mul, hq, one_mul] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  have hsum : X * P + X * Q = X := by rw [← mul_add, h, mul_one]
  have he : range X = range (X * P) ⊔ range (X * Q) := by
    apply le_antisymm
    · have hh := LinearMap.range_add_le (X * P) (X * Q)
      rw [hsum] at hh
      exact hh
    · exact sup_le (LinearMap.range_comp_le_range _ _) (LinearMap.range_comp_le_range _ _)
  have hd := finrank_sup_add_finrank_inf_eq (range (X * P)) (range (X * Q))
  rw [← he] at hd
  have hi : range (X * P) ⊓ range (X * Q) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have ht : P x = x := by
      obtain ⟨a,ha⟩ := hx.1
      rw [← ha, ← End.mul_apply, hp]
    exact ht.symm.trans (kills hz hx.2)
  rw [hi, finrank_bot, add_zero] at hd
  exact hd

theorem Shift.halving {T Q V W : End K E} {U L R : Bool → End K E}
    (h : Shift T Q V W U L R) (n : ℕ) : dim (T ^ n) = 2 * dim (T ^ (n+1)) := by
  have hm (b) : dim (T ^ n * R b) = dim (T ^ (n+1)) := by
    apply le_antisymm
    · rw [h.image_upper n b]
      exact dim_sandwich _ _ _
    · exact (h.image_lower n b) ▸ dim_sandwich (L b) (T ^ n * R b) (U b * V)
  rw [dim_split h.full (h.stable n true) (h.stable n false), hm, hm, two_mul]

theorem no_halving (a : ℕ → ℕ) (hpos : 0 < a 0) (h : ∀ n, a n = 2 * a (n+1)) : False := by
  have ht (n : ℕ) : 0 < a n ∧ a n + n ≤ a 0 := by
    induction n with
    | zero => exact ⟨hpos, by simp⟩
    | succ n ih => have := h n; omega
  have := ht (a 0)
  omega

theorem Shift.impossible [Nontrivial E] {T Q V W : End K E} {U L R : Bool → End K E}
    (h : Shift T Q V W U L R) : False := by
  apply no_halving (fun n => dim (T ^ n)) _ h.halving
  rw [pow_zero]
  change 0 < finrank K ↥(range (LinearMap.id (R := K) (M := E)))
  rw [LinearMap.range_id, finrank_top]
  exact finrank_pos_iff.mpr inferInstance

end Dimension
end TreeRank
end

/-! # Enforcing a commutator on a prescribed subspace -/

noncomputable section
namespace TreeRank

variable {A : Type*} [Ring A]

def advance (L : Letter → A) (i : Axis) := L (i,false) * L (i,true)
def retreat (L : Letter → A) (i : Axis) := L (i,true) * L (i,false)

def word (L : Letter → A) (b : Bool) :=
  retreat L none * retreat L (some b) * (advance L none * advance L (some b))

def reverseWord (L : Letter → A) (b : Bool) :=
  retreat L (some b) * retreat L none * (advance L (some b) * advance L none)

def march (L : Letter → A) (f : A) (b : Bool) : ℕ → A
  | 0 => f
  | n+1 => L (step b n) * march L f b n * L (step b n)

theorem march_end (L : Letter → A) (f : A) (b : Bool) :
    march L f b 8 = word L b * f * reverseWord L b := by
  simp only [march, word, reverseWord, advance, retreat, step, mul_assoc]

theorem march_sq {L : Letter → A} {f : A}
    (hl : ∀ l, L l * L l = 1) (hf : f * f = 1) (b : Bool) (n : ℕ) :
    march L f b n * march L f b n = 1 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact conj_square (hl _) ih

theorem march_star [StarRing A] {L : Letter → A} {f : A}
    (hl : ∀ l, star (L l) = L l) (hf : star f = f) (b : Bool) (n : ℕ) :
    star (march L f b n) = march L f b n := by
  induction n with
  | zero => exact hf
  | succ n ih => simp only [march, star_mul, hl, ih, mul_assoc]

variable {L : Letter → A}

theorem back_forth (h : ∀ l, L l * L l = 1) (i) :
    retreat L i * advance L i = 1 := by
  simp only [advance, retreat, mul_assoc, cancelL (h _), h]

theorem forth_back (h : ∀ l, L l * L l = 1) (i) :
    advance L i * retreat L i = 1 := by
  simp only [advance, retreat, mul_assoc, cancelL (h _), h]

theorem word_comm {x : A} (h : ∀ l, Commute x (L l)) (b : Bool) : Commute x (word L b) :=
  ((h _).mul_right (h _)).mul_right ((h _).mul_right (h _)) |>.mul_right
    (((h _).mul_right (h _)).mul_right ((h _).mul_right (h _)))

theorem word_fix {x : A} (h : ∀ l, L l * L l = 1) (b : Bool) :
    word L b * x = x ↔
      advance L none * advance L (some b) * x = advance L (some b) * advance L none * x := by
  have ha := forth_back h
  have hb := back_forth h
  constructor
  · intro he
    calc
      _ = advance L (some b) * advance L none * (word L b * x) := by
        simp only [word, ← mul_assoc, mul_assoc (advance L (some b)) (advance L none)
          (retreat L none), ha, mul_one, one_mul]
      _ = _ := by rw [he]
  · intro he
    rw [word, mul_assoc, he, ← mul_assoc, ← mul_assoc, mul_assoc (retreat L none)
      (retreat L (some b)) (advance L (some b)), hb, mul_one, hb, one_mul]

theorem reverse_fix {x : A} (h : ∀ l, L l * L l = 1) (b : Bool)
    (he : advance L none * advance L (some b) * x = advance L (some b) * advance L none * x) :
    reverseWord L b * x = x := by
  rw [reverseWord, mul_assoc, ← he, ← mul_assoc, ← mul_assoc,
    mul_assoc (retreat L (some b)) (retreat L none) (advance L none), back_forth h,
    mul_one, back_forth h, one_mul]

theorem star_word [StarRing A] (hl : ∀ l, star (L l) = L l) (b : Bool) :
    star (word L b) = reverseWord L b := by
  simp only [word, reverseWord, retreat, advance, star_mul, hl]

theorem control_mul {p x : A} (hp : p * p = p) (hc : Commute p x) (y : A) :
    control p x * control p y = control p (x * y) := by
  have he : p * x * p = p * x := by rw [mul_assoc, ← hc.eq, ← mul_assoc, hp]
  simp only [control, add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, he, hp]
  abel

theorem control_off {p x : A} (hp : p * p = p) (hc : Commute p x) :
    control p x * (1 - p) = 1 - p := by
  simpa [control] using control_mul hp hc 0

theorem control_on {p x : A} (hp : p * p = p) (hc : Commute p x) :
    control p x * p = x * p := by
  rw [control, add_mul, sub_mul, hp, one_mul, sub_self, add_zero, mul_assoc,
    ← hc.eq, ← mul_assoc, hp, hc.eq]

theorem control_word {p : A} (hp : p * p = p) (hc : ∀ l, Commute p (L l)) (b : Bool) :
    word (fun l => control p (L l)) b = control p (word L b) := by
  simp only [word, advance, retreat, mul_assoc]
  simp only [control_mul hp (hc _)]

theorem control_rev {p : A} (hp : p * p = p) (hc : ∀ l, Commute p (L l)) (b : Bool) :
    reverseWord (fun l => control p (L l)) b = control p (reverseWord L b) := by
  simp only [reverseWord, advance, retreat, mul_assoc]
  simp only [control_mul hp (hc _)]

theorem reverse_comm {x : A} (h : ∀ l, Commute x (L l)) (b : Bool) :
    Commute x (reverseWord L b) :=
  ((h _).mul_right (h _)).mul_right ((h _).mul_right (h _)) |>.mul_right
    (((h _).mul_right (h _)).mul_right ((h _).mul_right (h _)))

/-- The flip exchanges two complementary projections. The controlled word
is read on one half, and commutation with the flip propagates it to the other. -/
theorem uncontrol {p f w v x : A} (hp : p * p = p) (hf : f * f = 1)
    (flip : f * p * f = 1 - p) (hw : Commute p w) (hv : Commute p v)
    (hfW : Commute f w) (hfx : Commute f x) (hpx : Commute p x)
    (he : control p w * f * control p v * x = f * x) : w * x = x := by
  have hn : Commute (1 - p) x := (Commute.one_left x).sub_left hpx
  have hflip : p * f = f * (1 - p) := by rw [← flip, ← mul_assoc, cancelL hf]
  have hpf : control p w * f * (1 - p) = w * f * (1 - p) := by
    rw [mul_assoc, ← hflip, ← mul_assoc, control_on hp hw, mul_assoc, hflip, mul_assoc]
  have ht : w * f * (1 - p) * x = f * (1 - p) * x := by
    calc
      _ = control p w * f * control p v * (1 - p) * x := by
        rw [mul_assoc _ (control p v), control_off hp hv, hpf]
      _ = _ := by rw [mul_assoc _ (1 - p), hn.eq, ← mul_assoc, he, mul_assoc, ← hn.eq,
        ← mul_assoc]
  have ha : w * ((1 - p) * x) = (1 - p) * x := by
    rw [← hfW.eq] at ht
    have hh := congrArg (fun a => f * a) ht
    simp only [mul_assoc, cancelL hf] at hh
    exact hh
  have hb : w * (p * x) = p * x := by
    rw [mul_assoc w f, ← hflip] at ht
    have hh := congrArg (fun a => a * f) ht
    simp only [mul_assoc, hfx.eq, hf, mul_one] at hh
    exact hh
  calc
    _ = w * ((1 - p) * x + p * x) := by rw [← add_mul, sub_add_cancel, one_mul]
    _ = x := by rw [mul_add, ha, hb, ← add_mul, sub_add_cancel, one_mul]

theorem local_relation {p f x : A} {b : Bool} (hl : ∀ l, L l * L l = 1)
    (hp : p * p = p) (hf : f * f = 1) (flip : f * p * f = 1 - p)
    (hc : ∀ l, Commute p (L l)) (hfL : ∀ l, Commute f (L l))
    (hfx : Commute f x) (hpx : Commute p x)
    (he : march (fun l => control p (L l)) f b 8 * x = f * x) :
    advance L none * advance L (some b) * x = advance L (some b) * advance L none * x := by
  rw [march_end, control_word hp hc, control_rev hp hc] at he
  exact (word_fix hl b).mp (uncontrol hp hf flip (word_comm hc b)
    (reverse_comm hc b) (word_comm hfL b) hfx hpx he)

end TreeRank
end

/-! # A fixed finite system encoding the two branches of a shift -/

noncomputable section
namespace TreeRank.Binary

variable {A : Type*} [Ring A] [TwoUnit A] {Z : Name → A}
def letters (Z : Name → A) (l : Letter) := Z (.base (.letter l))

theorem transport (h : Realized sys Z) (i : Axis) :
    advance (letters Z) i * pos (Z (.base (source i))) * retreat (letters Z) i =
      pos (Z (.base (target i))) := by
  have hc : advance (letters Z) i * Z (.base (source i)) * retreat (letters Z) i =
      Z (.base (target i)) := by
    have ht : letters Z (i,true) * Z (.base (source i)) * letters Z (i,true) = Z (.mid i) :=
      h.conj (.transport i true)
    have hf : letters Z (i,false) * Z (.mid i) * letters Z (i,false) =
        Z (.base (target i)) := h.conj (.transport i false)
    rw [advance, retreat, mul_assoc _ (letters Z (i,true)), ← mul_assoc _ (letters Z (i,true)),
      mul_assoc (letters Z (i,false)), ht, hf]
  apply (twoUnit A).mul_left_cancel
  rw [two_pos, ← mul_assoc, ← mul_assoc, two_mul (advance _ _), ← mul_two,
    mul_assoc _ 2, two_pos, mul_add, mul_one, add_mul, hc, forth_back (L := letters Z) (fun _ => h.sq _)]

theorem route (h : Realized sys Z) (b : Bool) (n : Fin 8) :
    Z (.path b n) =
      march (fun l => control (pos (Z .z)) (letters Z l)) (Z .flip) b (n.val + 1) := by
  have hc (l : Letter) : control (pos (Z .z)) (letters Z l) = Z (.ctl l) :=
    (h.valid (.control l)).2
  have hr (k : Fin 8) : Z (.ctl (step b k.val)) * Z (previous b k) * Z (.ctl (step b k.val)) =
      Z (.path b k) := h.conj (.route b k)
  obtain ⟨n,hn⟩ := n
  induction n with
  | zero =>
    rw [← hr]
    simp [previous, march, hc]
  | succ n ih =>
    rw [← hr]
    simp only [previous, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    rw [ih (by omega)]
    conv_rhs => rw [march, hc]

theorem compare (h : Realized sys Z) (b : Bool) :
    Z (.path b 7) * pos (Z (.base .a)) = Z .flip * pos (Z (.base .a)) := by
  have hp : control (pos (Z (.base .a))) (Z (.path b 7)) = Z (.check b) :=
    (h.valid (.compare b true)).2
  have hf : control (pos (Z (.base .a))) (Z .flip) = Z (.check b) :=
    (h.valid (.compare b false)).2
  have hx : Commute (Z (.base .a)) (Z (.path b 7)) := (h.valid (.compare b true)).1
  have hy : Commute (Z (.base .a)) (Z .flip) := (h.valid (.compare b false)).1
  rw [← (pos_comm hx).eq, ← (pos_comm hy).eq]
  exact add_right_cancel (hp.trans hf.symm)

theorem local_commute (h : Realized sys Z) (b : Bool) :
    advance (letters Z) none * advance (letters Z) (some b) * pos (Z (.base .a)) =
      advance (letters Z) (some b) * advance (letters Z) none * pos (Z (.base .a)) := by
  have cz (x : Base) : Commute (Z .z) (Z (.base x)) := (h.valid (.commute true x)).1.symm
  have cf (x : Base) : Commute (Z .flip) (Z (.base x)) := (h.valid (.commute false x)).1.symm
  have flip : Z .flip * pos (Z .z) * Z .flip = 1 - pos (Z .z) := by
    have he : Z .flip * Z .z * Z .flip = - Z .z :=
      (h.conj .swap).trans (h.valid .opposite).2.symm
    apply (twoUnit A).mul_left_cancel
    rw [← pos_neg, two_pos, ← mul_assoc, ← mul_assoc, two_mul (Z .flip), ← mul_two,
      mul_assoc _ 2, two_pos, mul_add, mul_one, add_mul, he, h.sq]
  have he := compare h b
  rw [route h b 7] at he
  exact local_relation (L := letters Z) (fun _ => h.sq _) (pos_idem (h.sq .z)) (h.sq .flip)
    flip (fun l => pos_comm (cz (.letter l))) (fun l => cf (.letter l))
    (pos_comm (cf .a).symm).symm (pos_comm_both (cz .a)) he

theorem produces_shift (h : Realized sys Z) :
    Shift (advance (letters Z) none * pos (Z (.base .p))) (pos (Z (.base .q)))
      (advance (letters Z) none) (retreat (letters Z) none)
      (fun b => advance (letters Z) (some b)) (fun b => retreat (letters Z) (some b))
      (fun b => pos (Z (.base (.r b)))) := by
  have hright : advance (letters Z) none * pos (Z (.base .p)) * retreat (letters Z) none =
      pos (Z (.base .q)) := transport h none
  have hi (i) := back_forth (L := letters Z) (fun _ => h.sq _) i
  have hleft : pos (Z (.base .q)) * advance (letters Z) none =
      advance (letters Z) none * pos (Z (.base .p)) := by
    rw [← hright, mul_assoc _ (retreat _ _), hi, mul_one]
  refine ⟨hright, hleft, ?_, fun b => hi _, fun b => transport h (some b), ?_, h.full⟩
  · rw [← mul_assoc, hleft, mul_assoc, pos_idem (h.sq _)]
  · intro b
    have hp (k) : Commute (Z (.base .p)) (letters Z (some b,k)) :=
      (h.valid (.preserve b k)).1
    have hc : Commute (pos (Z (.base .p))) (advance (letters Z) (some b)) :=
      pos_comm ((hp false).mul_right (hp true))
    have hx : signOf (pos (Z (.base .p)) * pos (Z (.base .q))) = Z (.base .a) :=
      (h.valid .intersection).2
    have he := local_commute h b
    rw [← hx, pos_sign] at he
    rw [mul_assoc _ (pos (Z (.base .p))), hc.eq, ← mul_assoc, mul_assoc _ (pos _),
      he, mul_assoc (advance _ (some b)), ← mul_assoc (advance _ none), mul_assoc (advance _ (some b))]

theorem impossible {K E : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Nontrivial E] {Z : Name → Module.End K E}
    (h : Realized sys Z) : False := (produces_shift h).impossible

set_option synthInstance.maxSize 2048 in
theorem obstructed (K : Type*) [Field K] [NeZero (2 : K)] : Obstructed board K := by
  intro E _ _ _ _ F h
  obtain ⟨Z, hs, hv, hf⟩ := Script.decode (S := script) h
  obtain ⟨Z', hh⟩ := System.recover (S := sys) (Z := Z) ⟨hs,hv,hf⟩
  exact impossible hh

end TreeRank.Binary
end
