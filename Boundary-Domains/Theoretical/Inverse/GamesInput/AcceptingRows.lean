import Theoretical.Inverse.GamesInput.ProbeScalar

/-! # Vanishing of the rank sum forces every printed residual to vanish -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {q m l i j : ℕ} {G : Game n q} {f : ℕ → Mark} {T : ℕ → ℕ}
  {P Z W : Square d} {g : Core → Square d} {y : ℝ} {b : Bool}

theorem zero_entry (hz : X.rank=0) : X=0 := by
  rw [Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at hz
  exact toLin'.injective (hz.trans (map_zero _).symm)

theorem accepts (h : G.ranks P Z W=0) (a : Request) (ha : gameRows G a) :
    inspect (basis P Z W) a=0 := by
  simp only [Game.ranks,Nat.add_eq_zero_iff,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  obtain ⟨hs,⟨⟨⟨hd,hq⟩,hi⟩,hc⟩⟩ := h
  cases a with
  | shift j => exact zero_entry (hs j ha)
  | square j =>
    let i : Fin n := ⟨j,ha⟩
    have he := zero_entry (hd i (mem_univ _))
    rw [inspect,look,lens_sensor]
    exact he
  | edge i j =>
    obtain ⟨a,hh,rfl,rfl⟩ := ha
    rw [inspect,look,look,lens_sensor]
    exact zero_entry (hi a hh)
  | question l =>
    obtain ⟨j,rfl⟩ := ha
    rw [inspect,list_value]
    have he := zero_entry (hq j (mem_univ _))
    change massAt _ * (P-∑ i ∈ G.answers j, answersAt P Z W i)=0
    rw [he,mul_zero]
  | certify i j k t =>
    obtain ⟨a,rfl,rfl,rfl,rfl⟩ := ha
    rw [show Request.certify _ _ _ _=certRow G a by rfl,checked_value]
    exact zero_entry (hc a.val a.property)
  | skip => contradiction

theorem change_field (F : Coeff) (h : Registers .rational P Z W) :
    Registers F P Z W := by
  have he (A : Square d) (ha : Entries .rational A) : Entries F A := by
    intro i j
    obtain ⟨q,hq⟩ := ha i j
    rw [hq]
    exact F.rational_scalar q
  exact ⟨h.proj,h.move,h.read,he _ h.fieldP,he _ h.fieldZ,he _ h.fieldV⟩

end BoundaryDomains.Controller
