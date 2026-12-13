/- Adapted from openai/math OAI, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Converted to Lean modules; explicit exports and upstream autoImplicit setting. -/
module

public import OAI.LinearAlgebra.MatrixExponent.Integral.Interpolation
public import OAI.LinearAlgebra.TensorSpectrum.Additive.RankAnalysis
public import OAI.LinearAlgebra.MatrixExponent.LocalTensor
public import OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexMatrixTensor

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true


noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper
open OAI.MatrixMultiplication.Foundation

def matrixTensor (a b c : ℕ) :
    Tensor O (Fin a × Fin b) (Fin b × Fin c) (Fin c × Fin a) :=
  Tensor.matrixCoefficients (Fin a) (Fin b) (Fin c)

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper
