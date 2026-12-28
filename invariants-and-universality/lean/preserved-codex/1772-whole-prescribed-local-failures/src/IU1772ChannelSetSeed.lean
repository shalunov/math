import IU1772ChannelSetEffect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def BaseAt (M t A O H j K C X : ZFSet.{u}) :=
  ∃ L ∈ M, L = pairSep (StepLe M O) C C ∧
    ∃ F ∈ M, F = guest M t C K ∧
      ∃ Z ∈ M, Z = pull M (prod t t) C H ∧ X = seed A j K C L F Z

theorem base_iff (W : Space M) (tm : t ∈ M) (om : O ∈ M) (hm : H ∈ M) (km : K ∈ M) (cm : C ∈ M) :
    BaseAt M t A O H j K C X ↔ X = config M t A O H j K C := by
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,_,_,rfl,l⟩
    exact l
  exact fun k => ⟨_,Prefix.order_mem W cm om,rfl,_,guest_mem W tm cm km,rfl,_,
    pull_mem W (W.prod tm tm) cm hm,rfl,k⟩

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def baseTest (ht : Slot ctx t) (ha : Slot ctx a) (ho : Slot ctx o)
    (hh : Slot ctx h) (hj : Slot ctx j) (hk : Slot ctx k) (hc : Slot ctx c) (hx : Slot ctx x) :
    Test ctx (fun v => BaseAt M (t v) (a v) (o v) (h v) (j v) (k v) (c v) (x v)) := by
  have b : Test ctx.more.more.more (fun v => x v.2.2.2 =
      seed (a v.2.2.2) (j v.2.2.2) (k v.2.2.2) (c v.2.2.2) v.2.2.1 v.2.1 v.1) :=
    seedTest W ha.up.up.up hj.up.up.up hk.up.up.up hc.up.up.up Slot.new.up.up
      Slot.new.up Slot.new hx.up.up.up
  have p := onProd W ht.up.up.up ht.up.up.up
    (fun v Y => v.1 = pull M Y (c v.2.2.2) (h v.2.2.2))
    (pullTest W Slot.new hc.up.up.up.up hh.up.up.up.up Slot.new.up)
  have g := onProd W ht.up.up ht.up.up
    (fun v Y => v.1 = pairSep (fun a p => split M a fun x y => RawBit (k v.2.2) x y p)
      Y (c v.2.2)) (requestedTest W Slot.new hc.up.up.up hk.up.up.up Slot.new.up)
  exact ((orderTest W ho.up hc.up Slot.new).and (g.and (p.and b).ex).ex).ex
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
