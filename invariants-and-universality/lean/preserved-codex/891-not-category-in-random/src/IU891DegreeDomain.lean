import IU891ClassReadback

/-! The exact domain of the physical section is a set of this model.
    The bound includes arbitrary ranks of instruction traces via Separation. -/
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


set_option maxHeartbeats 15000000 in
theorem tuple_domain (M : Model.{u}) (I : M.obj) :
    ∃ D, ∀ d, M.mem d D ↔ Internal884.DegreeTuple I d := by
  obtain ⟨D,h⟩ := Internal884.ZF.separation
    (M.power (Internal884.prod I (M.power (M.power M.omega))))
    (Internal884.DegreeTuple I) (by iu884_formula)
  refine ⟨D,fun d => (h d).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,q,hi,⟨x,_,e⟩,eq⟩ := t.1 z hz
  rw [op_spec.mp eq]
  refine pair_mem.mpr ⟨hi,(M.power_spec _ _).mpr ?_⟩
  exact fun y hy => (M.power_spec _ _).mpr ((e y).mp hy).1

end IU891.CategoryBridge
