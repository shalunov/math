import IU1772SiteFamilySelect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode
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
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Loc" => Location (Data.space d₀) φ L V T E Res Allowed Ord₀ O A
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A

include lbl in
theorem location_iff : Loc i Z R ↔ Next₀ Z R := by
  constructor
  · rintro ⟨a,_,b,_,c,_,⟨_,_,_,v,k,l⟩,_,_,rfl,_,_,rfl,p⟩
    obtain ⟨_,_,_,y,s,m⟩ := lbl
    have eq := (d₀.scale.1.1.2 _ hi).unique v y
    have eq' := (d₀.table.tau.2.1.2 _ hi).unique k s
    have eq'' := (d₀.table.eta.2.1.2 _ hi).unique l m
    subst a b c
    exact p
  have W := d₀.space
  exact fun p => ⟨_,W.down d₀.bound lbl.1,_,W.down d₀.bound lbl.2.1,_,
    W.down d₀.bound lbl.2.2.1,lbl,_,(P₀).carrier_mem,rfl,_,(P₀).order_mem,rfl,p⟩

include hi lbl hn ht hy in
theorem location_bounds (sr : Pow M (prod L (prod L L)) Ξ) (a : Loc i Z R) :
    Z ⊆ pool X Y Ξ ∧ R ⊆ prod (pool X Y Ξ) (pool X Y Ξ) := by
  obtain ⟨_,_,_,_,d,_,rfl,rfl⟩ := (SiteCode.interpreted d₀ hi lbl hn ht hy).mp
    ((location_iff d₀ hi lbl).mp a)
  let Q := Prefix.stage d d.em
  have sub : Q.carrier ⊆ pool X Y Ξ := fun _ k =>
    SiteFamily.enclosed d₀ hi lbl hn ht hy sr (bounded d (im := d.em) k)
  refine ⟨sub,?_⟩
  intro x m
  obtain ⟨a,u,b,v,rfl⟩ := mem_prod.mp (Q.order_sub m)
  exact pair_mem_prod.mpr ⟨sub u,sub v⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
end
