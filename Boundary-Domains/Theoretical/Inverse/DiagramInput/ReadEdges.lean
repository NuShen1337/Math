import Theoretical.Inverse.DiagramInput.FirstRecord

/-! # One verified line for each shift, vertex and edge -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {q : Table (Fin n) d}

theorem stock_tests [NeZero n] (h : Fits F G.Adj s q) (hs : 0 ≤ s)
    (a : Request) (ha : graphRows (arcs G) a) : ‖inspect (stocked q) a‖ ≤ s := by
  cases a with
  | shift j =>
    have he : inspect (stocked q) (.shift j)=0 := no_shift d ha
    rw [he,norm_zero]
    exact hs
  | square j =>
    let i : Fin n := ⟨j,ha⟩
    have he : look (stocked q) j = place 0 (q i) := look_stock h.proj i
    rw [inspect,he,(place_proj _ (h.proj i)).idem,sub_self,norm_zero]
    exact hs
  | edge j k =>
    obtain ⟨p,hp,rfl,rfl⟩ := ha
    have he := (mem_filter.mp hp).2
    rw [inspect,look_stock h.proj,look_stock h.proj,place_mul]
    exact place_small _ (h.edge p.1 p.2 he)
  | _ => contradiction

end BoundaryDomains.Controller
