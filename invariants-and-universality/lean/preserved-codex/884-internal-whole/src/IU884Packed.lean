import IU884Model
import J821Statement

namespace InvariantsUniversality.Internal884.Bind
open ZF IU821FO
universe u
variable {M : Type u} [lang.Structure M] [ZF M]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8000 in
theorem encoded (I a F f : M) :
    ∃ R : M, ∀ z, z ∈ₘ R ↔ ∃ x y, IsOP x y z ∧ SelectRelation I a F f x y := by
  let P := fun z => ∃ x y, IsOP x y z ∧ SelectRelation I a F f x y
  obtain ⟨R,h⟩ := separation (prod (power ωₘ) (power ωₘ)) P (by unfold P; iu884_formula)
  refine ⟨R, fun z => (h z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
  obtain ⟨x,y,e,hx,hy,_⟩ := k
  rw [op_spec.mp e]
  exact op_mem.mpr ⟨power_spec.mpr hx,power_spec.mpr hy⟩

theorem packed {I a F f : M} (ha : TapeList I a) (hF : ArbitraryMap I F)
    (hf : Injection f (prod I ωₘ) ωₘ) :
    ∃ R : M, Typed (model M) R ∧ Total (model M) R ∧
      ∀ x y : Bitstream M, Rel R x y ↔ SelectRelation I a F f x.v y.v := by
  obtain ⟨R,h⟩ := encoded I a F f
  have e (x y : Bitstream M) : Rel R x y ↔ SelectRelation I a F f x.v y.v := by
    change op x.v y.v ∈ₘ R ↔ _
    rw [h]
    constructor
    · rintro ⟨z,t,k,r⟩
      obtain ⟨a',b'⟩ := op_inj (op_spec.mp k)
      rwa [a',b']
    exact fun k => ⟨_,_,op_spec.mpr rfl,k⟩
  refine ⟨R,?_,?_,e⟩
  · intro z hz
    obtain ⟨x,y,k,hx,hy,_⟩ := (h z).mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,op_spec.mp k⟩
  · intro x
    obtain ⟨y,t⟩ := selector_relation_total ha hF hf x.v x.sub
    exact ⟨⟨y,t.2.1⟩,(e x _).mpr t⟩

end InvariantsUniversality.Internal884.Bind
