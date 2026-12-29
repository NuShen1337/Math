import Theoretical.Bounds.EdgeCapacity.CompressionTrace
import Paper.Bounds.EdgeCapacity.DirectRead
import Theoretical.Bounds.EdgeCapacity.CornerSetup
import Paper.Bounds.Expansion.WordDecode

/-! # Decoding the measurements over the coefficient field of the configuration -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

/-- Read both columns and the full corner in the very order of the
configuration, with its original coefficient field. -/
theorem decode_at_order [Fintype V] (h : Setup G b k n t) (hk : 0 < k)
    {T : Table (Network (listFor G b k n)) d} (hd : 0 < d)
    (hT : Full (layout (listFor G b k n)) F T)
    (hc : coordinate (T (leftNode (listFor G b k n)))) :
    let P := T (leftNode (listFor G b k n))
    let Q := T (rightNode (listFor G b k n))
    ∃ (s : ℕ) (Z : Cells V b k s) (A B : Block ℂ d s),
      0 < s ∧ d = (t+2)*s ∧ Admissible F Z ∧ (∀ i j, Entries F (Z i j)) ∧
      Entries F A ∧ Entries F B ∧
      Aᴴ*A = (t:ℂ) • (1 : Square s) ∧
      Bᴴ*B = ((t+1:ℕ):ℂ) • (1 : Square s) ∧
      Aᴴ*B = (16:ℂ) • defect G Z ∧ P = flat t A ∧ Q = flat (t+1) B ∧
      compress t k P Q = restrictTo t A (normalizedSquare k (defect G Z)) ∧
      rankValue (compress t k P Q) = rankValue (defect G Z) / (t+2 : ℝ) ∧
      mass (compress t k P Q) = hsSquare (defect G Z) / ((t+2 : ℝ)*k^2) := by
  have : Nontrivial (Output G b k n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [h.size]; exact lt_of_lt_of_le (by decide) h.large.1)
  obtain ⟨r,hr,-⟩ := h.square
  obtain ⟨m,W,X,hw,hx,hm,h₁,h₂⟩ :=
    read_at_order (S := listFor G b k n) hT (h.size.trans hr) hc
  obtain ⟨Z,hz,hf,he⟩ := word_decode (G := G) (n := n) hx
  obtain ⟨ha,hb,hc'⟩ := pair_grams hw hx
  rw [h.size] at hm h₁ h₂ ha hb
  have hp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hd : 0 < (t+2)*m)
  have hd' : 0 < t := lt_of_lt_of_le (by decide) h.large.1
  let S := listFor G b k n
  have hfield (j : Check S) :
      Entries F (pack W (shape (rules S) (uniform (Option (Output G b k n)) X) j)) :=
    hw.stack_entries (shape_field (fun _ => hx.field) j)
  refine ⟨m,Z,leftCol S W X,rightCol S W X,hp,hm,hz,hf,hfield (.inr false),
    hfield (.inr true),ha,hb,hc'.trans he,h₁,h₂,?_⟩
  rw [h₁,h₂]
  exact ⟨compression_gram hd' hk (hc'.trans he),pair_cost hw hx he h.size hk⟩

theorem decode_compression [Fintype V] (h : Setup G b k n t) (hk : 0 < k)
    (ha : Measured F G b k n t p P) :
    ∃ (s : ℕ) (Z : Cells V b k s), 0 < s ∧ Admissible F Z ∧ (∀ i j, Entries F (Z i j)) ∧
      rankValue P = rankValue (defect G Z) / (t+2 : ℝ) ∧
      mass P = hsSquare (defect G Z) / ((t+2 : ℝ)*k^2) := by
  obtain ⟨hd,_,T,hT,hc,_,rfl⟩ := ha
  obtain ⟨m,Z,_,_,hp,-,hz,hf,-,-,-,-,-,-,-,-,hm⟩ := decode_at_order h hk hd hT hc
  exact ⟨m,Z,hp,hz,hf,hm⟩

end BoundaryDomains.Bounds.Capacity
