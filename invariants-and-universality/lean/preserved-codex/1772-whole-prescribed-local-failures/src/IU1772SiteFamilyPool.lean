import IU1772SiteCodeSite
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
def pool (X Y R : ZFSet.{u}) := prod (prod (reservoir X Y) (prod X Y)) R

theorem pool_index (W : Space M) (h : Hyp M D L) (sx : Pow M L X)
    (sy : Pow M (prod L L) Y) (sr : Pow M (prod L (prod L L)) R) :
    Indexed M (pool X Y R) := by
  have a := base_index W h
  have b := Indexed.product W h a a
  have c := Indexed.product W h (Indexed.power W h a sx) (Indexed.power W h b sy)
  exact Indexed.product W h (Indexed.product W h (Indexed.product W h c c) c)
    (Indexed.power W h (Indexed.product W h a b) sr)

theorem label_room (o : OrdinalSet L) (el : e ∈ L) (tl : t ∈ L) :
    entries e t ⊆ prod L (prod L L) := by
  intro x h
  obtain ⟨i,m,a,k,rfl⟩ := mem_prod.mp h
  obtain ⟨z,u,y,v,rfl⟩ := mem_prod.mp k
  refine pair_mem_prod.mpr ⟨o.1 _ el _ m,pair_mem_prod.mpr ⟨?_,o.1 _ tl _ v⟩⟩
  rcases mem_insert_iff.mp u with rfl|u
  · exact tl
  exact o.1 _ tl _ u

theorem first_room (o : OrdinalSet L) (tl : t ∈ L) (sx : Pow M L X) (sy : Pow M (prod L L) Y)
    {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y') : first M n t Y' ⊆ prod X Y := by
  intro x h
  obtain ⟨a,ha,f,k,rfl,_⟩ := mem_pairSep.mp h
  obtain ⟨sa,am,_⟩ := short_iff.mp ha
  have s := o.1 _ tl
  obtain ⟨fm,r⟩ := (hy.2 _).mp k
  refine pair_mem_prod.mpr ⟨(sx.2 _).mpr ⟨am,fun _ p => s _ (sa p)⟩,(sy.2 _).mpr ⟨fm,?_⟩⟩
  intro z p
  obtain ⟨i,it,j,jt,rfl⟩ := mem_prod.mp (r p)
  exact pair_mem_prod.mpr ⟨s _ it,s _ jt⟩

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
include lbl in
theorem enclosed (sr : Pow M (prod L (prod L L)) R) :
    D₁ ⊆ pool X Y R := by
  intro x h
  obtain ⟨a,l,f,r,rfl⟩ := mem_prod.mp h
  obtain ⟨b,m,c,k,rfl⟩ := mem_prod.mp l
  obtain ⟨s,fm,_⟩ := short_iff.mp r
  have a := first_room (n := n) d₀.ordinal lbl.2.1 d₀.supports d₀.incidences hy
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨(fiber_iff.mp m).1,a k⟩,
    (sr.2 _).mpr ⟨fm,fun _ l => label_room d₀.ordinal lbl.2.2.1 lbl.2.1 (s l)⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
end
