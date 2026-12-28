import IU4101InternalRawVirtualPayload
import IU4101ChartOriginalJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Chart
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101InternalCollapse
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
theorem relative_virtual_raw_point
    (s : Setting M) {p : IU823FO.Real M} {b c T A₀ L O : M.obj}
    (P : PresentationIn s p b c T A₀ L O) {A F G : (inner p).obj}
    (tables : VirtualPayloadInputs (inner p).omega P.H.a A F G) :
    ∃ D : (inner p).obj, (inner p).mem D P.X ∧ ∀ i B : (inner p).obj,
      IU4102.val D i B ↔ (inner p).mem i P.H.a ∧ VirtualRow (inner p).omega A F G i B := by
  obtain ⟨D,hD,read⟩ := simultaneous_raw_virtual_payload
    (inner_zf p) (innerOmega p) tables
  exact ⟨D,(P.raw D).mpr hD,read⟩

theorem relative_virtual_reduced_point
    (s : Setting M) {p : IU823FO.Real M} {b c T A₀ L O g : M.obj}
    (P : PresentationIn s p b c T A₀ L O) {A F G R d : (inner p).obj}
    (tables : VirtualPayloadInputs (inner p).omega P.H.a A F G)
    (inside : ReductionIn s P (g := g) d R) :
    ∃ x y : (inner p).obj, (inner p).mem x P.X ∧ IU4102.val d x y ∧
      IU4102.row P.H.C P.c₀ y ∧ ∀ i B : (inner p).obj,
        IU4102.val x i B ↔ (inner p).mem i P.H.a ∧
          VirtualRow (inner p).omega A F G i B := by
  obtain ⟨x,hx,read⟩ := relative_virtual_raw_point s P tables
  obtain ⟨y,hy⟩ := IU4103.total inside.2.1.1 hx
  exact ⟨x,y,hx,hy,(IU4103.typed inside.2.1.1 hy).2,read⟩

end IU4101Chart
