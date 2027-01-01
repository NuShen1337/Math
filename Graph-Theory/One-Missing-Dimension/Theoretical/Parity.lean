import Theoretical.Transfer
import Theoretical.Shift

/-! # Rank estimates on an almost saturated cell

No division by two is used. Each incident bit on a truth table costs at
most the deficiency of its binary cell, even for non-self-adjoint matrices.
-/

noncomputable section
namespace TreeRank
open Module LinearMap Submodule

universe u v
variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]

def cost (R : Submodule K E) (f : End K E) := finrank K ↥(R.map f)

section Cost
variable {R S : Submodule K E} {d : ℕ} {f g : End K E}

omit [FiniteDimensional K E] in
@[simp] theorem cost_one (R : Submodule K E) : cost R 1 = finrank K R := by
  change finrank K ↥(R.map LinearMap.id) = _
  rw [Submodule.map_id]

omit [FiniteDimensional K E] in
theorem cost_eq (h : ∀ x ∈ R, f x = g x) : cost R f = cost R g := by
  have he : f.domRestrict R = g.domRestrict R := LinearMap.ext (fun x => h _ x.property)
  rw [cost, cost, ← range_domRestrict, ← range_domRestrict, he]

omit [FiniteDimensional K E] in
theorem cost_zero (h : R ≤ ker f) : cost R f = 0 := by
  have he : R.map f = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rw [map_le_iff_le_comap]
    exact fun _ hx => h hx
  rw [cost, he, finrank_bot]

theorem cost_add (R : Submodule K E) (f g : End K E) : cost R (f + g) ≤ cost R f + cost R g := by
  have hd := finrank_sup_add_finrank_inf_eq (R.map f) (R.map g)
  have he := Submodule.finrank_mono (Submodule.map_add_le R f g)
  unfold cost
  omega

theorem cost_mul (h : S.map g ≤ R) (f : End K E) : cost S (f * g) ≤ cost R f := by
  change finrank K ↥(S.map (f.comp g)) ≤ _
  rw [Submodule.map_comp]
  exact Submodule.finrank_mono (Submodule.map_mono h)

theorem cost_extend (hs : S ≤ R) (hd : finrank K R ≤ finrank K S + d) (f : End K E) :
    cost R f ≤ cost S f + d := by
  obtain ⟨C,hc⟩ := S.exists_isCompl
  have he : S ⊔ (C ⊓ R) = R := by
    rw [← sup_inf_assoc_of_le C hs, hc.sup_eq_top, top_inf_eq]
  have hz : S ⊓ (C ⊓ R) = ⊥ := (hc.disjoint.mono_right inf_le_left).eq_bot
  have ht := finrank_sup_add_finrank_inf_eq S (C ⊓ R)
  rw [he, hz, finrank_bot] at ht
  have hh := finrank_sup_add_finrank_inf_eq (S.map f) ((C ⊓ R).map f)
  rw [← Submodule.map_sup, he] at hh
  have hl := Submodule.finrank_map_le f (C ⊓ R)
  unfold cost
  omega

end Cost

variable {V J : Type} [Fintype V] [DecidableEq J] {B : Board V J}
    {P : V → End K E} {R : Submodule K E} {d : ℕ}

/-- The transfer lower bound furnishes exactly this information. -/
structure Near (B : Board V J) (P : V → End K E) (R : Submodule K E) (d : ℕ) : Prop extends
    Packing B.graph P where
  close : ∀ j, finrank K R ≤ finrank K ↥(spanCell B P R j) + d

omit [FiniteDimensional K E] in
theorem cell_fixed (h : Packing B.graph P) (j : J) :
    spanCell B P R j ≤ ker ((∑ v ∈ B.cells j, P v) - 1) :=
  sum_fixes (fun i _ => h.idem i) (cell_edge (B := B) h j) _ (fun _ => inf_le_left)

theorem Near.cell (h : Near B P R d) (j : J) : cost R ((∑ v ∈ B.cells j, P v) - 1) ≤ d := by
  have he := cost_extend (spanCell_le B P R j) (h.close j) ((∑ v ∈ B.cells j, P v) - 1)
  rw [cost_zero (cell_fixed (B := B) h.toPacking j), zero_add] at he
  exact he

omit [FiniteDimensional K E] in
/-- Every event of a clique sends its cell span into the residual space. -/
theorem cell_maps (h : Packing B.graph P) {j : J} {v : V} (hv : v ∈ B.cells j) :
    (spanCell B P R j).map (P v) ≤ R := by
  rw [map_le_iff_le_comap]
  refine Finset.sup_le fun i hi x hx => ?_
  change P v x ∈ R
  by_cases he : v = i
  · subst i
    rw [fixes (h.idem v) hx.1]
    exact hx.2
  · rw [show P v x = 0 from kills (cell_edge (B := B) h j v hv i hi he) hx.1]
    exact R.zero_mem

namespace Script

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {S : Script X I} {F : Event X I → End K E}

def minus (F : Event X I → End K E) (x : X) := F (var x false)

def table (S : Script X I) (F : Event X I → End K E) (R : Submodule K E) (i : I) :=
  spanCell S.board F R (.inr (.inl i))

def selectRows (F : Event X I → End K E) (i : I) (b : Bool × Bool → Bool) :=
  ∑ t : Bool × Bool, if b t then 0 else F (row i t)

omit [FiniteDimensional K E] in
theorem row_maps (h : Near S.board F R d) (i : I) (b : Bool × Bool → Bool) :
    (S.table F R i).map (selectRows F i b) ≤ R := by
  rw [map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, selectRows, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro t _
  split
  · exact R.zero_mem
  · have ht : row i t ∈ S.board.cells (.inr (.inl i)) := (S.board.mem_cells _ _).mpr rfl
    exact (map_le_iff_le_comap.mp (cell_maps (R := R) (B := S.board) h.toPacking ht)) hx

omit [FiniteDimensional K E] in
theorem table_fixes (h : Near S.board F R d) (i : I) {x : E} (hx : x ∈ S.table F R i) :
    (∑ t : Bool × Bool, F (row i t)) x = x := by
  rw [← S.sum_row]
  exact sub_eq_zero.mp (cell_fixed (B := S.board) (R := R) h.toPacking _ hx)

theorem incidence (h : Near S.board F R d) (i : I) (x : X) (b : Bool × Bool → Bool)
    (he : ∀ t, S.Conflict (var x (!(b t))) (row i t)) :
    cost (S.table F R i) (minus F x - selectRows F i b) ≤ d := by
  let U := F (var x true) + F (var x false)
  let W := selectRows F i b
  have ha : U * W = minus F x * ∑ t : Bool × Bool, F (row i t) := by
    unfold U W selectRows minus
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hz := h.edge _ _ (S.edge (he t))
    cases ht : b t <;> rw [ht] at hz
    · simp only [Bool.false_eq_true, ↓reduceIte, add_mul, Bool.not_false] at *
      rw [hz, zero_add]
    · simp only [Bool.not_true, ↓reduceIte, mul_zero] at *
      exact hz.symm
  have heq : cost (S.table F R i) (minus F x - W) =
      cost (S.table F R i) ((U - 1) * W) := by
    apply cost_eq
    intro y hy
    rw [sub_mul, ha, one_mul, LinearMap.sub_apply, LinearMap.sub_apply, End.mul_apply,
      table_fixes h i hy]
  have hb := h.cell (.inl x)
  rw [S.sum_var] at hb
  exact heq.le.trans ((cost_mul (row_maps h i b) (U-1)).trans hb)

end Script
end TreeRank
end

/-! # Characteristic two has a uniform positive gap

The argument uses only fourteen commuting products and one opposite pair.
No sign projection or division by two is used in this characteristic.
-/

noncomputable section
namespace TreeRank
open Module

universe u v
variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {R : Submodule K E} {d : ℕ}

omit [FiniteDimensional K E] in
theorem twice_zero (hc : (2 : K) = 0) (x : End K E) : x + x = 0 := by
  rw [← two_smul K x, hc, zero_smul]

theorem plus_cost {x y : End K E} {a b : ℕ} (hx : cost R x ≤ a) (hy : cost R y ≤ b) :
    cost R (x + y) ≤ a + b := (cost_add R x y).trans (Nat.add_le_add hx hy)

namespace Script
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {S : Script X I} {F : Event X I → End K E}

theorem prod_cost (hc : (2 : K) = 0) (h : Near S.board F R d)
    (i : I) (x y z : X) (he : S.gate i = prodGate x y z) :
    cost R (minus F x + minus F y + minus F z) ≤ 4 * d := by
  let a : Bool × Bool → Bool := Prod.fst
  let b : Bool × Bool → Bool := Prod.snd
  let c : Bool × Bool → Bool := fun t => t.1 == t.2
  have hx := incidence h i (S.gate i).x a (fun t => .first i t)
  have hy := incidence h i (S.gate i).y b (fun t => .second i t)
  have hz := incidence h i (S.gate i).z (fun t => (S.gate i).rule.truth t.1 t.2)
    (fun t => .result i t)
  rw [he] at hx hy hz
  have ht := plus_cost (plus_cost hx hy) hz
  change cost (S.table F R i) (minus F x - selectRows F i a + (minus F y - selectRows F i b) +
    (minus F z - selectRows F i c)) ≤ _ at ht
  have heq : selectRows F i a + selectRows F i b + selectRows F i c = 0 := by
    unfold selectRows
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases t with ⟨_ | _, _ | _⟩ <;> simp [a,b,c,twice_zero hc]
  rw [← add_sub_add_comm, ← add_sub_add_comm, heq, sub_zero] at ht
  have hu := cost_extend (spanCell_le S.board F R (.inr (.inl i))) (h.close _)
    (minus F x + minus F y + minus F z)
  unfold table at ht
  omega

theorem opp_cost (h : Near S.board F R d) (i : I) (x z : X)
    (he : S.gate i = ⟨.opp, x, x, z⟩) :
    cost R (minus F x + minus F z - 1) ≤ 3 * d := by
  let a : Bool × Bool → Bool := Prod.fst
  let c : Bool × Bool → Bool := fun t => !t.1
  have hx := incidence h i (S.gate i).x a (fun t => .first i t)
  have hz := incidence h i (S.gate i).z (fun t => (S.gate i).rule.truth t.1 t.2)
    (fun t => .result i t)
  rw [he] at hx hz
  have ht := plus_cost hx hz
  change cost (S.table F R i)
    (minus F x - selectRows F i a + (minus F z - selectRows F i c)) ≤ _ at ht
  have heq : selectRows F i a + selectRows F i c = ∑ t : Bool × Bool, F (row i t) := by
    unfold selectRows
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases t with ⟨_ | _, _⟩ <;> simp [a,c]
  rw [← add_sub_add_comm, heq] at ht
  have hh : cost (S.table F R i) (minus F x + minus F z - 1) ≤ d + d := by
    apply le_trans _ ht
    exact le_of_eq (cost_eq (fun y hy => by rw [LinearMap.sub_apply, LinearMap.sub_apply,
      table_fixes h i hy, End.one_apply]))
  have hu := cost_extend (spanCell_le S.board F R (.inr (.inl i))) (h.close _)
    (minus F x + minus F z - 1)
  unfold table at hh
  omega

end Script

/-- Cancellation in the six commuting triples, with ranks of the residuals. -/
theorem six_cost (hc : (2 : K) = 0) {i j k a b c e f g t : End K E}
    (h₀ : cost R (i + a + b) ≤ d) (h₁ : cost R (j + b + c) ≤ d)
    (h₂ : cost R (c + t + e) ≤ d) (h₃ : cost R (i + e + f) ≤ d)
    (h₄ : cost R (k + f + g) ≤ d) (h₅ : cost R (a + t + g) ≤ d) :
    cost R (j + k) ≤ 6 * d := by
  have ht := plus_cost (plus_cost (plus_cost h₀ h₁) h₂) (plus_cost (plus_cost h₃ h₄) h₅)
  have he : (i + a + b + (j + b + c) + (c + t + e)) +
      (i + e + f + (k + f + g) + (a + t + g)) = j + k := by
    calc
      _ = j + k + ((i+a+b+c+t+e+f+g) + (i+a+b+c+t+e+f+g)) := by abel
      _ = _ := by rw [twice_zero hc, add_zero]
  rw [he] at ht
  omega

namespace Script

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {S : Script X I} {F : Event X I → End K E}

theorem triple_bound (hc : (2 : K) = 0) (h : Near S.board F R d)
    (i : I) (he : (S.gate i).rule = .prod) :
    cost R (minus F (S.gate i).x + minus F (S.gate i).y + minus F (S.gate i).z) ≤ 4 * d := by
  apply prod_cost hc h i
  rw [prodGate, ← he]

end Script

namespace System
open Script

set_option synthInstance.maxSize 2048

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [DecidableEq X]
    [DecidableEq I] [DecidableEq J] {S : System X I J}
    {F : Event (Signals X J) (Gates X I J) → End K E}

def original (x : X) : Signals X J := Six.old (Split.old x)

/-- Six product gates identify the two split bits up to rank 24d.
The splitting product then bounds every old negative bit by 28d. -/
theorem bit_bound (hc : (2 : K) = 0) (h : Near S.compile.board F R d)
    (x : X) : cost R (minus F (original x)) ≤ 28 * d := by
  have hi (n : Fin 6) : (S.compile.gate (.inr (.inl x,n))).rule = .prod := by fin_cases n <;> rfl
  have ht (n : Fin 6) := triple_bound hc h _ (hi n)
  let Y : Signals X J := Six.old (Split.y x)
  let Z : Signals X J := Six.old (Split.z x)
  have hy : cost R (minus F Y + minus F Z) ≤ 6 * (4 * d) :=
    six_cost hc (ht 0) (ht 1) (ht 2) (ht 3) (ht 4) (ht 5)
  have hz : cost R (minus F Y + minus F Z + minus F (original x)) ≤ 4 * d :=
    triple_bound hc h (.inl (.inr (x,true))) rfl
  have hh := plus_cost hy hz
  rw [← add_assoc, twice_zero hc, zero_add] at hh
  omega

theorem parity (hc : (2 : K) = 0) (h : Near S.compile.board F R d)
    (i : I) (x y : X) (he : S.gate i = ⟨.opp, x,x,y⟩) : finrank K R ≤ 59 * d := by
  have ht := plus_cost (bit_bound hc h x) (bit_bound hc h y)
  have hv : S.compile.gate (.inl (.inl i)) = ⟨.opp, original x, original x, original y⟩ := by
    change ((S.gate i).rename Split.old).rename Six.old = _
    rw [he]
    rfl
  have hu := opp_cost h _ _ _ hv
  have hh := plus_cost ht hu
  have hneg : -(1 : End K E) = 1 := neg_eq_of_add_eq_zero_left (twice_zero hc _)
  rw [← add_sub_assoc, twice_zero hc, zero_sub, hneg, cost_one] at hh
  omega

end System

namespace Binary
set_option synthInstance.maxSize 2048

theorem char_two_bound (hc : (2 : K) = 0)
    {F : Event (Signals Name Rel) (Gates Name Law Rel) → End K E}
    (h : Near board F R d) : finrank K R ≤ 59 * d :=
  System.parity (S := sys) hc h .opposite .z .neg rfl

end Binary
end TreeRank
end
