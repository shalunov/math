import AlgebraAPI1645

/-! Restriction of the host laws to smaller Boolean conditions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

section
variable {p r : B} {κ : Cardinal.{u}} {G : GroupName B κ}

theorem GroupName.Laws.restrict (h : G.Laws r) (hp : p ≤ r) : G.Laws p where
  ext q hq := h.ext q (hq.trans hp)
  unit_mem := hp.trans h.unit_mem
  inv_mem q hq := h.inv_mem q (hq.trans hp)
  mul_mem q hq := h.mul_mem q (hq.trans hp)
  inv_congr q hq := h.inv_congr q (hq.trans hp)
  mul_congr q hq := h.mul_congr q (hq.trans hp)
  assoc q hq := h.assoc q (hq.trans hp)
  left q hq := h.left q (hq.trans hp)
  right q hq := h.right q (hq.trans hp)
  inverse q hq := h.inverse q (hq.trans hp)

theorem GroupName.abelian.restrict (h : G.abelian r) (hp : p ≤ r) : G.abelian p :=
  ⟨h.1.restrict hp, fun q hq => h.2 q (hq.trans hp)⟩

theorem Law.holds.restrict {L : Law} (h : L.holds r G) (hp : p ≤ r) : L.holds p G := by
  refine ⟨h.1.restrict hp, ?_⟩
  cases L with
  | two => exact fun q hq => h.2 q (hq.trans hp)
  | exponent _ _ => exact ⟨fun q hq => h.2.1 q (hq.trans hp), fun q hq => h.2.2 q (hq.trans hp)⟩
  | derived _ _ => exact ⟨fun q hq => h.2.1 q (hq.trans hp), fun q hq => h.2.2 q (hq.trans hp)⟩
  | small _ => exact ⟨fun q hq => h.2.1 q (hq.trans hp), fun he q hq => h.2.2 he q (hq.trans hp)⟩

theorem TensorName.Laws.restrict {I : Type u} {T : TensorName B I κ}
    (h : T.Laws r) (hp : p ≤ r) : T.Laws p where
  inputs i := (h.inputs i).restrict hp
  out := h.out.restrict hp
  mem q hq := h.mem q (hq.trans hp)
  congr q hq := h.congr q (hq.trans hp)
  additive q hq := h.additive q (hq.trans hp)

end

theorem groupRestrict (a κ : Cardinal.{u}) (L : Law) (i : Bool) (p : B) (H : GroupName B κ) :
    (groups B a κ L i).host ⊤ H → (groups B a κ L i).host p H := by
  cases i with
  | false => exact fun h : H.Laws ⊤ => h.restrict le_top
  | true => exact fun h : L.holds ⊤ H => h.restrict le_top

theorem tensorRestrict (I : Type u) (a κ : Cardinal.{u}) (p : B) (H : TensorName B I κ) :
    (tensors B I a κ).host ⊤ H → (tensors B I a κ).host p H :=
  fun h : H.Laws ⊤ => h.restrict le_top

end IU1645
end

#print axioms IU1645.groupRestrict
#print axioms IU1645.tensorRestrict
