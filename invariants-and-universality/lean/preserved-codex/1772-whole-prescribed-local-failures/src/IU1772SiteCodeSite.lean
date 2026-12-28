import IU1772SiteCodeRead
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

variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Steps₀" => Stages (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e D₁
local notation "Layout₀" => Layout (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t e
  (InternalForcing.carrier Q₀) (InternalForcing.orderCode Q₀) (InternalForcing.orderCode A₀)
local notation "Next₀" => Continuation (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) O A n t e
local notation "From" => Anchored (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e

include lbl B am hn ht hy in
theorem site_exists (h : Hyp M D L) (z : CollectionZF M) (ol : O ⊆ L) :
    ∃ Z ∈ M, ∃ R ∈ M, Next₀ Z R := by
  have W := d₀.space
  obtain ⟨c,_,_,p,u,_,_,b,bm,k⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨Ω,pv⟩ := W.power u.1
  have ip := site_index d₀ hi h
  obtain ⟨χ,cm,a⟩ := high_exists W h o om ol ip (prod e t) (bundle A₁)
  have ic := self_index W cm a.2.1
  obtain ⟨s,sm,κ,lm,ns⟩ := numbers_exist W h ip ic
  obtain ⟨S,rm,m⟩ := available d₀ hi lbl B hn ht hy om o am cm lm sm h z c p pv bm k.1
  have iv := Indexed.power W h (indexed_below W (c.index W) u.1 u.2) pv
  obtain ⟨Γ,gm,g⟩ := produce W c.upper.tm c.upper.rt.1.1 u.1 pv iv ht (A₀).order_mem rm
    bm (books_mem W u.1 ht) k.1 (host_mem W ht (A₀).carrier_mem)
  have d : Iteration A₀ n t e S b Ω Γ :=
    ⟨W,hn,ht,c.upper.tm,c.lower.reg,c.upper.rt.1.1,rm,bm,k,pv,gm,g⟩
  have pack : From b Ω S := ⟨_,W.prod d.em ht,rfl,χ,cm,a,κ,lm,s,sm,ns,_,W.prod cm cm,rfl,m⟩
  let Q := Prefix.stage d d.em
  exact ⟨_,Q.carrier_mem,_,Q.order_mem,
    (interpreted d₀ hi lbl hn ht hy).mpr ⟨_,_,_,_,d,pack,rfl,rfl⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
