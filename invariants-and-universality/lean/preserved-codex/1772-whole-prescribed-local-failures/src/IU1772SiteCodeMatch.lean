import IU1772SiteCodeStructure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => Placement.enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "H₁" => Ample M L (InternalForcing.carrier P₀) (prod e t) (bundle A₁)

variable {φ : Sentence}
local notation "Steps₀" => Stages (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e D₁
local notation "Layout₀" => Layout (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t e
  (InternalForcing.carrier Q₀) (InternalForcing.orderCode Q₀) (InternalForcing.orderCode A₀)
local notation "Next₀" => Continuation (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) O A n t e

include lbl in
theorem layout_iff : Layout₀ Z R ↔ Steps₀ Z R := by
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,_,_,rfl,_,_,rfl,_,_,rfl,b⟩
    exact b
  have W := d₀.space
  have em := W.down d₀.bound lbl.2.2.1
  have m := empty_mem W ht
  have rm := trimTable_mem W (P₀).carrier_mem hn ht em
  have am : bundle A₁ ∈ M := bundle_mem W
    (ground_inputs d₀ hi lbl hn ht hy (empty_book (U := D₁) W ht)) m
  have p := (A₀).carrier_mem
  have km : request M t (A₀).carrier ∅ ∈ M := guest_mem W ht p (zero_mem W ht p m)
  exact fun l => ⟨_,host_mem W ht p,rfl,_,rm,rfl,_,km,rfl,_,am,rfl,_,
    raw_mem W p hn ht em,rfl,l⟩

theorem continuation_iff : Next₀ Z R ↔ Layout₀ Z R := by
  constructor
  · rintro ⟨_,_,rfl,K,_,g,_,_,rfl,_,_,rfl,_,_,rfl,_,_,rfl,b⟩
    have eq : K = Y' := ZFSet.ext fun _ => (g.2 _).trans (hy.2 _).symm
    subst K
    exact b
  exact fun l => ⟨_,d₀.space.prod ht ht,rfl,_,hy.1,hy,_,(Q₀).carrier_mem,rfl,_,
    (Q₀).order_mem,rfl,_,(A₀).carrier_mem,rfl,_,(A₀).order_mem,rfl,l⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
