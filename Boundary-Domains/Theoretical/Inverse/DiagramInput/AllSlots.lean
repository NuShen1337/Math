import Theoretical.Inverse.DiagramInput.BankSum
import Theoretical.Inverse.DiagramInput.ReadEdges
import Theoretical.Foundations.Tables.Amplification

/-! # A graph witness in every positive multiple of its slot dimension -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {q : Table (Fin n) d} {z : ℝ}

theorem stock_witness [NeZero n] (h : Fits F G.Adj s q) (hs : 0 ≤ s)
    (hw : Spelling f m l n (graphRows (arcs G))) (hr : z-r*n ≤ score q) :
    Realizes F (convert true f) m l s r (z/n) (stocked q) := by
  have he : ∀ i, Entries F (q i) := h.coeff
  have hp := canonical h.proj he
  have ha := hw.graph_output (stocked q)
  rw [pool_stock h.proj] at ha
  apply hw.realizes hp hs (in_pool h.proj he) (stock_tests h hs)
  · rw [show basis (slotProjection d (0 : Fin n)) (cycleStep d n) (Residual.reflect (bank q)) = stocked q by rfl,ha]
    exact bank_entries he
  · rw [show basis (slotProjection d (0 : Fin n)) (cycleStep d n) (Residual.reflect (bank q)) = stocked q by rfl,ha]
    exact bank_proj h.proj
  · rw [show basis (slotProjection d (0 : Fin n)) (cycleStep d n) (Residual.reflect (bank q)) = stocked q by rfl,ha,bank_rank h.proj,Nat.cast_mul,← div_div]
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    rw [show z/n-r=(z-r*n)/n by rw [sub_div,mul_div_cancel_right₀ _ hn.ne']]
    exact div_le_div_of_nonneg_right hr hn.le

theorem multiples_stock (hn : 0<n) (hs : 0 ≤ s) (hr : 0<r)
    (hw : Spelling f m l n (graphRows (arcs G))) (he : z ≤ envelope F G.Adj s) :
    ∃ a : ℕ, 0 < a ∧ ∀ b : ℕ, 0 < b → a ∣ b → ∃ g : Core → Square b,
      Realizes F (convert true f) m l s r (z/n) g := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨d,hd,q,hq,ht⟩ := witness_below_envelope hs
    (lt_of_lt_of_le (sub_lt_self _ (by positivity : 0 < r*n)) he)
  refine ⟨d*n,by positivity,?_⟩
  rintro b hb ⟨k,rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hb)
  rw [Nat.mul_right_comm]
  refine ⟨_,stock_witness (hq.amplified k) hs hw ?_⟩
  rwa [amplify_score hq hk]

end BoundaryDomains.Controller
