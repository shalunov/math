import CohenWords
import Predecessor.Ordinary
open InvariantsUniversality.Chapter8.RawBudgetGame
variable (A G T : Tape) (g : FirstJump.Prescribed.OneGeneric A G)
variable (w : CohenWords.WeakThree (InvariantsUniversality.Chapter8.MissingMass.join (A,G)) T)
#check CohenWords.generic_weak (LeastPred.recover A G g) w
#check CohenWords.weak_pair g (LeastPred.recover A G g) w
#print axioms LeastPred.recover
#print axioms CohenWords.generic_weak
#print axioms CohenWords.weak_pair
