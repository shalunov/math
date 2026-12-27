import QOBinding
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

open IU823FO IU622F
variable {B : Model.{u}} {mode : IU622.Mode} {L : IU622.Data (native B) mode}
  {P T V W d p : B.obj}

open IU622Join

/-- The domain omitted by the tagged maps consists of exactly the elements
of D whose class meets K, including every tag on such a class. -/
def Meeting (L : IU622.Data (native B) mode) (K Y : B.obj) : Prop :=
  ∀ d, B.mem d Y ↔ B.mem d L.D ∧ ∃ y, B.mem y K ∧ IU622.Hits (native B) .tagged d y

theorem meeting {X Y K : B.obj} (o : Omission L P K X Y) : Meeting L K Y := by
  have k := o.2.2.2.1
  have r := o.2.2.2.2.2.2.1
  have s := IU622.tagged_sub L.tagged r k
  intro d
  exact ⟨fun h => ⟨s d h,(L.tagged_hit (zf B) r k (s d h)).mp h⟩,
    fun h => (L.tagged_hit (zf B) r k h.1).mpr h.2⟩

/-- No AD-plus or HC input. One P,K works for both independently indexed
families. The final implication already handles (iii), (iv) and (v). -/
theorem qomit_joint_verified (H : IU622.Data (native B) .hc)
    (L : IU622.Data (native B) .tagged) (rows : L.κ = H.κ) (rels : L.E = H.E)
    (ad : IU823FO.AD B) :
    ∃ P K X Y, IU622F.Perfect B H.C P ∧ IU622F.Perfect B H.C K ∧
      Omission H P K X Y ∧ Omission L P K X Y ∧ L.D = H.D ∧ Meeting L K Y ∧
      (∀ d, B.mem d X → ¬ B.mem d Y) ∧
      ToProduct B L.κ L.C X ∧ ToProduct B L.κ L.C Y ∧ (Direct L → Sizes L X Y) := by
  obtain ⟨P,K,X,Y,p,k,o,v,e,d,x,y,card⟩ := qomit_joint_moving H L rows rels ad
  exact ⟨P,K,X,Y,p,k,o,v,e,meeting v,d,x,y,fun h => card (direct_moves h)⟩

/-- Each output mode alone. The public theorem supplies the empty family
in the other mode. -/
theorem qomit_single_verified (L : IU622.Data (native B) mode) (ad : IU823FO.AD B) :
    ∃ P K X Y, IU622F.Perfect B L.C P ∧ IU622F.Perfect B L.C K ∧
      Omission L P K X Y ∧ Meeting L K Y ∧
      ToProduct B L.κ L.C X ∧ ToProduct B L.κ L.C Y ∧ (Direct L → Sizes L X Y) := by
  obtain ⟨P,K,X,Y,p,k,o,x,y,card⟩ := qomit_moving L ad
  exact ⟨P,K,X,Y,p,k,o,meeting o,x,y,fun h => card (direct_moves h)⟩

/-- Exact local inlet on an already interpreted model. -/
theorem qomit_joint_conditional [IU611.ZF (native B)]
    (H : IU622.Data (native B) .hc) (L : IU622.Data (native B) .tagged)
    (rows : L.κ = H.κ) (rels : L.E = H.E) (ad : IU823FO.AD B)
    (forward : Positive B → HCForward (native B)) :
    ∃ P K X Y, IU622F.Perfect B H.C P ∧ IU622F.Perfect B H.C K ∧
      Omission H P K X Y ∧ Omission L P K X Y ∧ L.D = H.D ∧ Meeting L K Y ∧
      (∀ d, B.mem d X → ¬ B.mem d Y) ∧
      (Positive B → AnyCondition L → Sizes L X Y) := by
  obtain ⟨P,K,X,Y,p,k,o,v,e,m,d,_,_,card⟩ := qomit_joint_verified H L rows rels ad
  exact ⟨P,K,X,Y,p,k,o,v,e,m,d,fun a h => card (.inr (.inr (any_to_moving a (forward a) h)))⟩

/-- The full assertion on arbitrary ZF membership structures. The last
implications concern exactly the witnesses produced under ordinary AD. -/
def Printed622 (B : Model.{u}) : Prop :=
  IU823FO.AD B →
  (∀ (mode : IU622.Mode) (L : IU622.Data (native B) mode),
    ∃ P K X Y, IU622F.Perfect B L.C P ∧ IU622F.Perfect B L.C K ∧
      Omission L P K X Y ∧ Meeting L K Y ∧
      (Positive B → AnyCondition L → Sizes L X Y)) ∧
  (∀ (H : IU622.Data (native B) .hc) (L : IU622.Data (native B) .tagged),
    L.κ = H.κ → L.E = H.E →
    ∃ P K X Y, IU622F.Perfect B H.C P ∧ IU622F.Perfect B H.C K ∧
      Omission H P K X Y ∧ Omission L P K X Y ∧ L.D = H.D ∧ Meeting L K Y ∧
      (∀ d, B.mem d X → ¬ B.mem d Y) ∧
      (Positive B → AnyCondition L → Sizes L X Y))

/-- Nominal target only. The following theorem records its open dependency. -/
def printed_qomit_6_2_2 : Prop := ∀ B : Model.{u}, Printed622 B

theorem printed_qomit_6_2_2_of_hcForward (provider : HCProvider.{u}) :
    printed_qomit_6_2_2.{u} := by
  intro M ad
  constructor
  · intro mode L
    obtain ⟨P,K,X,Y,p,k,o,m,_,_,card⟩ := qomit_single_verified L ad
    exact ⟨P,K,X,Y,p,k,o,m,fun a h => card (.inr (.inr (positive_moves provider a h)))⟩
  intro H L rows rels
  obtain ⟨P,K,X,Y,p,k,o,v,e,m,d,_,_,card⟩ := qomit_joint_verified H L rows rels ad
  exact ⟨P,K,X,Y,p,k,o,v,e,m,d,fun a h => card (.inr (.inr (positive_moves provider a h)))⟩

end IU622Bind
