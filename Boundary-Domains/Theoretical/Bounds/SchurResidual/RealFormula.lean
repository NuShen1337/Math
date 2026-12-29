import Theoretical.Bounds.SchurResidual.RealInput

/-! # The integer formula with a transpose and explicit fourth power -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

theorem real_formula (X Y : IntegerArray d) (b p q : ℕ) :
    embed (symmetricTest b p q X Y) =
      FiniteTest.residual ((q:GaussianInt) • (embed X * embed Y)) (p*b*b) := by
  rw [symmetricTest,embed_sub,embed_smul,embed_one,embed_smul,embed_mul,embed_transpose,
    embed_mul,FiniteTest.residual,Matrix.conjTranspose_smul,star_natCast,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  push_cast
  rw [show ((p:GaussianInt)*b*b)^2 = (p:GaussianInt)^2*(b:GaussianInt)^4 by ring,
    ← sq (q:GaussianInt)]

theorem real_symmetric (X Y : IntegerArray d) (b p q : ℕ) :
    (rational (symmetricTest b p q X Y)).IsSymm := by
  have he : (symmetricTest b p q X Y).IsSymm :=
    (Matrix.isSymm_one.smul _).sub ((Matrix.isSymm_transpose_mul_self (X*Y)).smul _)
  show (rational (symmetricTest b p q X Y))ᵀ = _
  exact congrArg rational he

end BoundaryDomains.Bounds.Schur
