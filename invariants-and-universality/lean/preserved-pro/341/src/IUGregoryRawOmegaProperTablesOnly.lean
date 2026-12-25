import IUGregoryRawOmegaRankBitsCore
import IUGregoryActualOriginalAddressEqualityTape
import IUGregoryActualDirectParserPhysicalSchema

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- The old ambient table part of the final real certificate.
Both models are on external Nat, and truth agrees for the actual
complete parser register rather than a renamed chosen fragment. -/
structure RawOmegaProperTables (C : RawOmegaRankCode) (root : ℕ) where
  parser : RawBank
  validParser : parser.ValidDirectParser C.mem C.nums (C.nums 0) (C.nums 1) (C.nums 2) (C.nums 3)
  lower : RelationTape ℕ
  upper : RelationTape ℕ
  lowerTruth : RawTruth
  upperTruth : RawTruth
  old : ℕ→ℕ
  injectiveOld : Injective old
  properOld : ¬Surjective old
  validLower : parser.validTruth (addressEqualityTape C.nums lower) lowerTruth
  validUpper : parser.validTruth (addressEqualityTape C.nums upper) upperTruth
  agreement : lowerTruth.agrees upperTruth old
  top : lowerTruth 0 (root+4) Fin.elim0=true

end InvariantsUniversality.GregoryFragment
