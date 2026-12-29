import Paper.Foundations.Groups.SectorImage
import Theoretical.Foundations.FiniteImages.ScalarPhase

/-! # Simultaneously exact tables, exact word and arbitrarily small quartic residual -/

noncomputable section
namespace BoundaryDomains.RootTable

open RankCost Forms
open scoped Matrix.Norms.L2Operator

theorem scalar_residual {d : ℕ} [NeZero d] (z : ℂ) :
    ‖quartic (z • (1 : Sq d))‖ = ‖z^4-z^3-z^2-z+1‖ := by
  have he : quartic (z • (1 : Sq d)) = (z^4-z^3-z^2-z+1) • (1 : Sq d) := by
    simp only [quartic,smul_pow,one_pow,sub_smul,add_smul,one_smul]
  rw [he,norm_smul,norm_one,mul_one]

theorem image_assignment (j : ℕ) (hj : 0 < j) :
    ∃ (d : ℕ) (_ : NeZero d) (T U V : Table d) (Z : Sq d),
      Links T U V ∧ T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Sq d) ∧ (U g).val ∈ unitary (Sq d) ∧
        (V g).val ∈ unitary (Sq d)) ∧ Z ∈ unitary (Sq d) ∧ Z = phase T U V ∧
      ‖quartic Z‖ ≤ 10*Real.pi/(↑(Order^j-1 : ℕ) : ℝ) := by
  have hm : 0 < Order^j-1 := Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt hj)
    (Nat.lt_pow_self (n:=j) (a:=Order) (by decide)))
  obtain ⟨ξ,hξ,he⟩ := small_scalar _ hm
  obtain ⟨d,hd,T,U,V,hl,hT,hU,hV,hc,hu,hp⟩ := exact_phase j hj ξ hξ
  refine ⟨d,hd,T,U,V,ξ.val • (1 : Sq d),hl,hT,hU,hV,hc,hu,?_,hp.symm,?_⟩
  · constructor
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.1,one_smul]
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.2,one_smul]
  rwa [scalar_residual]

theorem vanishing_assignment {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (_ : NeZero d) (T U V : Table d) (Z : Sq d),
      Links T U V ∧ T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Sq d) ∧ (U g).val ∈ unitary (Sq d) ∧
        (V g).val ∈ unitary (Sq d)) ∧ Z ∈ unitary (Sq d) ∧ Z = phase T U V ∧
      ‖quartic Z‖ < ε ∧ d ≤ unitLoss T U V Z ∧ d ≤ 2*firstLoss T U V Z := by
  obtain ⟨n,hn⟩ := exists_nat_gt (10*Real.pi/ε)
  obtain ⟨d,hd,T,U,V,Z,hl,hT,hU,hV,hc,hu,hZ,hp,he⟩ :=
    image_assignment (n+1) (Nat.succ_pos n)
  refine ⟨d,hd,T,U,V,Z,hl,hT,hU,hV,hc,hu,hZ,hp,he.trans_lt ?_,
    unit_loss hl hT hU hV hZ,first_loss hl hZ⟩
  have hm : n+1 ≤ Order^(n+1)-1 := by
    have := Nat.lt_pow_self (n:=n+1) (a:=Order) (by decide)
    omega
  have hb : 10*Real.pi/ε < (↑(Order^(n+1)-1 : ℕ) : ℝ) :=
    hn.trans_le (by exact_mod_cast Nat.le_trans (Nat.le_succ n) hm)
  have hh : (0:ℝ)<(↑(Order^(n+1)-1 : ℕ) : ℝ) :=
    lt_trans (by positivity) hb
  rw [div_lt_iff₀ hh,mul_comm ε]
  exact (div_lt_iff₀ hε).mp hb

end BoundaryDomains.RootTable
