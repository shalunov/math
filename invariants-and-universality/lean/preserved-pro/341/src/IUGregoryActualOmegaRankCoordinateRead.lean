import IUGregoryRawOmegaRankBitsCore
import IUGregoryActualRawBorelTestSetCalculus

open Set Function MeasureTheory
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace RawOmegaRankCode
open RawBorelTest

variable {Z : Type u} [MeasurableSpace Z] (C : Z→RawOmegaRankCode)

structure CoordinateRead : Prop where
  mem : ∀ a b, Measurable (fun z=>(C z).mem a b)
  nums : ∀ n, Measurable (fun z=>(C z).nums n)
  omega : Measurable (fun z=>(C z).omega)
  rank : ∀ n, Measurable (fun z=>(C z).rank n)
  rankLE : ∀ a b, Measurable (fun z=>(C z).rankLE a b)

end RawOmegaRankCode
end InvariantsUniversality.GregoryFragment
