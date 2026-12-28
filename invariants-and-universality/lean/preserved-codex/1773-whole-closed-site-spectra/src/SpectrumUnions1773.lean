import SpectrumFamily1773

/-! Read both suprema literally as unions of sets in the ground. This also identifies the selected predecessors by their original indices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

open Order

def segment (L V p : ZFSet.{u}) := ZFSet.sep (fun t => ∃ j ∈ p, pair j t ∈ V) L

theorem segment_mem (W : Space M) (hl : L ∈ M) (hv : V ∈ M) (hp : p ∈ M) :
    segment L V p ∈ M := by
  have v := two hp hv
  obtain ⟨B,bm,u⟩ := select W hl v (Test.someIn W (parameter v 0)
    (Test.edge W Slot.new input.up (parameter v 1).up))
  have e : segment L V p = B := ZFSet.ext fun _ => ZFSet.mem_sep.trans (u _).symm
  exact e.symm ▸ bm

theorem cut_union (o : OrdinalSet L) (V p : ZFSet.{u}) :
    cut L V p = ZFSet.sUnion (segment L V p) := by
  ext x
  rw [Shared.cut,ZFSet.mem_sep,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨_,j,hj,t,tl,jt,k⟩
    exact ⟨t,ZFSet.mem_sep.mpr ⟨tl,j,hj,jt⟩,k⟩
  rintro ⟨t,ht,k⟩
  obtain ⟨tl,j,hj,jt⟩ := ZFSet.mem_sep.mp ht
  exact ⟨o.1 _ tl _ k,j,hj,t,tl,jt,k⟩

theorem selected_below_mem (W : Space M) (rm : r ∈ M) (jm : J ∈ M) : r ∩ J ∈ M := by
  have v := two jm rm
  obtain ⟨B,bm,u⟩ := select W rm v (Test.mem input (parameter v 0))
  have e : r ∩ J = B := ZFSet.ext fun _ => ZFSet.mem_inter.trans (u _).symm
  exact e.symm ▸ bm

theorem jump_union (o : OrdinalSet r) :
    ZFSet.sUnion (r ∩ J) = r ↔ CofSelected J r := by
  constructor
  · intro e x hx
    have h : x ∈ ZFSet.sUnion (r ∩ J) := by rwa [e]
    obtain ⟨y,m,xy⟩ := ZFSet.mem_sUnion.mp h
    exact ⟨y,(ZFSet.mem_inter.mp m).1,(ZFSet.mem_inter.mp m).2,xy⟩
  intro h
  ext x
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y,m,xy⟩
    exact o.1 _ (ZFSet.mem_inter.mp m).1 _ xy
  intro hx
  obtain ⟨y,yr,yj,xy⟩ := h _ hx
  exact ⟨y,ZFSet.mem_inter.mpr ⟨yr,yj⟩,xy⟩

theorem jump_indices (o : OrdinalSet D) (d : Data M D L V T E J X Y) (s : Input M D) (p : ZFSet.{u})
    (hp : p ∈ through D) (pl : Limit p) (y : ZFSet.{u}) :
    y ∈ cut L V p ∩ selected D L T s.val ↔
      ∃ j ∈ p, j ∈ s.val ∧ pair j y ∈ T := by
  obtain ⟨δ,rfl⟩ := (show ∃ δ, D = ord δ from ⟨_,(rank_code o).symm⟩)
  obtain ⟨i,rfl⟩ := through_iff.mp hp
  have H : Row M δ L V := ⟨d.space,d.dom,d.bound,d.ordinal,d.values,d.scale⟩
  have tab := data_table d s
  constructor
  · intro m
    obtain ⟨lt,k⟩ := ZFSet.mem_inter.mp m
    obtain ⟨j,hj,rfl⟩ := (Row.selected_iff tab _).mp k
    exact ⟨_,order_code.mpr ((H.jump_cut tab i (limit_code.mp pl) j).mp lt),hj,
      Row.tau_edge tab j⟩
  rintro ⟨j,ji,js,jy⟩
  obtain ⟨a,ai,rfl⟩ := element ji
  obtain ⟨k,rfl⟩ := coordinate (ai.trans_le i.property)
  have e := (tab.tau.2.1.2 _ (listed δ k)).unique jy (Row.tau_edge tab k)
  exact e.symm ▸ ZFSet.mem_inter.mpr ⟨(H.jump_cut tab i (limit_code.mp pl) k).mpr ai,
    (Row.selected_iff tab _).mpr ⟨k,js,rfl⟩⟩

end ClosedSites.Model.Preparation
end
