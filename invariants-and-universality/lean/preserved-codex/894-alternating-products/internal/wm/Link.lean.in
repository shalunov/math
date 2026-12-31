import CohenInternal.Word
import FirstJump.Internal.Shifted.Density
import Predecessor.ModelMeeting
import Predecessor.Model
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Prescribed.Internal (OneGeneric)

section
universe u
variable {M : Model.{u}} (ad : AD M) (A W G R : Real M) (n : N M)
variable (g : OneGeneric A G) (r : CohenWords.Internal.WeakThree (join A G) R)
#check CohenWords.Internal.theorem_3_1 ad
  (fun {_} d p => FirstJump.Internal.Shifted.dense_cylinder ad d p) A W n
#check CohenWords.Internal.lemma_3_3 ad
  (fun {_} d p => FirstJump.Internal.Shifted.dense_cylinder ad d p) A W n
#check CohenWords.Internal.corollary_3_2 ad
  (fun {_} d p => FirstJump.Internal.Shifted.dense_cylinder ad d p)
  LeastPred.Internal.generic_residual A
#check CohenWords.Internal.generic_weak (LeastPred.Internal.recover ad A G g) r
#print axioms FirstJump.Internal.Shifted.dense_cylinder
#print axioms LeastPred.Internal.generic_residual
#print axioms LeastPred.Internal.recover
end
