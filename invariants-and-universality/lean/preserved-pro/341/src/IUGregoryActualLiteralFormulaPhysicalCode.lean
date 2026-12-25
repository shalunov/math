import IUGregoryCanonicalFragmentLanguageCore
import IUGregoryActualHCOriginalLiteralObjects
import Mathlib.Data.Fin.VecNotation

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical
noncomputable def Formula.physicalSetCode :
    {n : ℕ} → Formula n → HCUniverse.{0}
  | _, .equal i j => HCUniverse.atomFrame 0 ![i,j]
  | _, .relation l e => HCUniverse.atomFrame (l+1) e
  | _, .neg p => HCUniverse.orderedPair (HCUniverse.numeral 1) p.physicalSetCode
  | _, .conjunction ps => HCUniverse.orderedPair (HCUniverse.numeral 3)
      (HCUniverse.listed (fun i=>(ps i).physicalSetCode))
  | _, .existsOne p => HCUniverse.orderedPair (HCUniverse.numeral 2) p.physicalSetCode
end InvariantsUniversality.GregoryFragment
