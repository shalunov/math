import PinnedBridge
import Jump

open Set Filter Function EastonGround Cardinal
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse
open scoped Classical

namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {H : Set X}
variable {P : Type u} [Preorder P]

/-- The original ambient Borel codes are used on both forcings.
Both evaluations belong to H and both names are stable. -/
def BoundOn (κ : Cardinal.{u}) (E : Setoid X) (H : Set X) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] (C : HostBorelCoding X)
    (V : ℕ → ℕ → PosetRO P), ForcesBorel V (C.code '' H) → HostTest C E V V →
    ∃ (Q : Type u) (_ : Preorder Q) (_ : Nonempty Q), #Q ≤ κ ∧
      ∃ W : ℕ → ℕ → PosetRO Q, ForcesBorel W (C.code '' H) ∧
        HostTest C E W W ∧ HostTest C E V W

def GroundOn (E : Setoid X) (H : Set X) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] (C : HostBorelCoding X),
    HostBooleanPinnedOn C (actualPosetROIndependentProduct P P) E.r H

theorem encode (C : HostBorelCoding X) (mH : MeasurableSet H) {t : Path P → H} (ht : Name t) :
    ∃ V : ℕ → ℕ → PosetRO P, ForcesBorel V (C.code '' H) ∧
      (fun a => (t a).val) =ᶠ[gen P] fun a => C.back (eval V a) := by
  obtain ⟨V,hV⟩ := (ht.comp measurable_subtype_coe).realize C
  refine ⟨V,(forces_iff V (C.code_image_borel mH)).mpr ?_,?_⟩
  · exact hV.mono fun a h => ⟨(t a).val,(t a).property,h.symm⟩
  · filter_upwards [hV] with a ha
    rw [ha,C.back_code]

theorem decode [Nonempty P] (C : HostBorelCoding X) (mH : MeasurableSet H)
    {V : ℕ → ℕ → PosetRO P} (hv : ForcesBorel V (C.code '' H)) :
    ∃ t : Path P → H, Name t ∧
      (fun a => (t a).val) =ᶠ[gen P] fun a => C.back (eval V a) := by
  have hit := (forces_iff V (C.code_image_borel mH)).mp hv
  obtain ⟨b,hb⟩ := hit.exists
  let _ : Nonempty H := ⟨⟨_,C.back_image_mem hb⟩⟩
  let e := MeasurableEmbedding.subtype_coe mH
  refine ⟨_,((name_eval V).comp C.backBorel).comp e.measurable_invFun,?_⟩
  filter_upwards [hit] with a ha
  exact congrArg Subtype.val (e.leftInverse_invFun ⟨_,C.back_image_mem ha⟩)

variable [StandardBorelSpace X]

theorem boundOn_iff (κ : Cardinal.{u}) (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) (mH : MeasurableSet H) :
    BoundOn κ E H ↔ Supports κ (restrictE E H) := by
  constructor
  · intro b P _ ne t ht coh
    let _ : Nonempty X := ⟨(t ⟨fun _ => Classical.choice ne,fun _ _ _ => le_rfl⟩).val⟩
    let C := HostBorelCoding.make X
    obtain ⟨V,hv,et⟩ := encode C mH ht
    obtain ⟨Q,o,e,sz,W,hw,ww,vw⟩ := b P C V hv ((hostTest_iff C E mE et et).mpr coh)
    obtain ⟨s,hs,es⟩ := decode C mH hw
    exact ⟨Q,o,e,sz,s,hs,(hostTest_iff C E mE es es).mp ww,(hostTest_iff C E mE et es).mp vw⟩
  · intro b P _ _ C V hv vv
    obtain ⟨t,ht,et⟩ := decode C mH hv
    obtain ⟨Q,o,e,sz,s,hs,ss,ts⟩ := b P t ht ((hostTest_iff C E mE et et).mp vv)
    obtain ⟨W,hw,es⟩ := encode C mH hs
    exact ⟨Q,o,e,sz,W,hw,(hostTest_iff C E mE es es).mpr ss,(hostTest_iff C E mE et es).mpr ts⟩

theorem groundOn_iff (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) (mH : MeasurableSet H) :
    GroundOn.{u,x} E H ↔ Pinned.{u,x} (restrictE E H) := by
  have meas (C : HostBorelCoding X) (x : X) : MeasurableSet {z | E.r (C.back z) x} :=
    mE.preimage (C.backBorel.prodMk measurable_const)
  constructor
  · intro b P _ ne t ht coh
    let _ : Nonempty X := ⟨(t ⟨fun _ => Classical.choice ne,fun _ _ _ => le_rfl⟩).val⟩
    let C := HostBorelCoding.make X
    obtain ⟨V,hv,et⟩ := encode C mH ht
    obtain ⟨x,hx,vx⟩ := b P C V hv ((hostTest_iff C E mE et et).mpr coh)
    refine ⟨⟨x,hx⟩,?_⟩
    filter_upwards [et,(forces_iff V (meas C x)).mp vx] with a ha hh
    change E.r (t a).val x
    rw [ha]
    exact hh
  · intro b P _ _ C V hv vv
    obtain ⟨t,ht,et⟩ := decode C mH hv
    obtain ⟨x,hx⟩ := b P t ht ((hostTest_iff C E mE et et).mp vv)
    refine ⟨x.val,x.property,(forces_iff V (meas C x.val)).mpr ?_⟩
    filter_upwards [et,hx] with a ha hh
    rw [← ha]
    exact hh

end
end Pins
#print axioms Pins.boundOn_iff
#print axioms Pins.groundOn_iff
