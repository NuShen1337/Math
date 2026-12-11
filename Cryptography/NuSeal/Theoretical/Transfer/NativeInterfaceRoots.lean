import Theoretical.Compiler.CompilerBijectionExamples
import Theoretical.Compiler.EveryAnswerProbability
import Theoretical.Primitives.NativePrimitiveCorrespondence
import Theoretical.Transfer.ExecutablePrimeSelection

/-! Public entry point for the native-interface and parsimonious-compiler
extension. Cryptographic premises remain explicit in the security root types.
-/
namespace NuSeal.NativeInterfaceRoots

alias all_answer_canonicality := Compiler.every_answer_canonical
alias matrix_answer_reconstruction := Compiler.PinnedProgram.MatrixFwd_MatrixExt
alias exact_checked_success := EveryAnswer.ExactCompiler.checked_success_probability
alias classical_ind := NativePrimitiveCorrespondence.classical_ind_from_reference_primitives
alias quantum_ind := NativePrimitiveCorrespondence.quantum_ind_from_reference_primitives
alias executable_prime_matches := executablePrimeAbove_eq

end NuSeal.NativeInterfaceRoots

#print axioms NuSeal.NativeInterfaceRoots.all_answer_canonicality
#print axioms NuSeal.NativeInterfaceRoots.classical_ind
#print axioms NuSeal.NativeInterfaceRoots.quantum_ind
