import IU891DegreeDomain
import IU891PhysicalSection
import IU891ReverseAD
import IU884Whole
import IU881Full

/-! Only the CategoryInRandom alternative of the original gate theorem. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
open IU881
namespace IU891.CategoryBridge
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

theorem section_constant (ad : IU823FO.AD M) {I a g : M.obj}
    (ha : lists M I a) (hg : Maps M (vectors M I) (IU882.Q M) g) :
    ∃ q, M.mem q (IU882.Q M) ∧
      Fair M (fun z => read M g (vector M I a z) = q) := by
  obtain ⟨D,domain⟩ := tuple_domain M I
  obtain ⟨q,E,hq,_,full,values⟩ :=
    Internal884.printed_8_8_4 M.obj (ReverseAD.history_ad M ad)
      I a (sectionGraph M I D g) ha.1 (physical_list a ha) (arbitrary_map domain hg)
  refine ⟨q,target_iff.mp hq,?_⟩
  have native := fairAE_to_native ha.1 (fun z => M.mem z E) full
  exact native.mono (fun z hz => value_eq ha z (values _ hz))

end IU891.CategoryBridge

namespace IU891.Ordered
universe u
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}} {W T : Word M} {F : M.obj}

/-- The original section at the tagged supplier cannot be nonconstant
    in the stated sense. This uses no additional reduction hypothesis. -/
theorem not_CategoryInRandom (ad : IU823FO.AD M) :
    ¬ CategoryInRandom W T F := by
  rintro ⟨j,_,tagged,p,_,hg,diff⟩
  let k := catIndex W T F j
  have lt : k < W.n := W.tagged k.v tagged
  have ha : lists M (W.rows k) (read M W.params k.v) := (W.random k lt tagged).parameters
  obtain ⟨q,_,eq⟩ := CategoryBridge.section_constant ad ha hg
  obtain ⟨_,yes,no⟩ := IU881.Freeze.realize (eq.inter (diff q))
  exact no yes

end IU891.Ordered
