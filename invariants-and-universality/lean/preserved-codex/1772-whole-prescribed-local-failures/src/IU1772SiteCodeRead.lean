import IU1772SiteCodeMatch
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
local notation "From" => Anchored (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e

include lbl hy in
theorem interpreted :
    Next₀ Z R ↔ ∃ B₀ Ω S Γ, ∃ d : Iteration A₀ n t e S B₀ Ω Γ,
      From B₀ Ω S ∧ Z = (Prefix.stage d d.em).carrier ∧ R = (Prefix.stage d d.em).orderCode := by
  rw [continuation_iff d₀ hi hn ht hy,layout_iff d₀ hi lbl hn ht hy]
  constructor
  · rintro ⟨_,_,rfl,B₀,bm,b,Ω,_,pv,S,sm,c,Γ,gm,k,rfl,rfl⟩
    obtain ⟨_,rn,_,te⟩ := d₀.true_labels hi lbl
    have d : Iteration A₀ n t e S B₀ Ω Γ :=
      ⟨d₀.space,hn,ht,d₀.space.down d₀.bound lbl.2.2.1,rn,te.2.1.1,sm,bm,b,pv,gm,k⟩
    exact ⟨B₀,Ω,S,Γ,d,c,rfl,rfl⟩
  rintro ⟨B₀,Ω,S,Γ,d,c,rfl,rfl⟩
  have W := d₀.space
  exact ⟨_,books_mem W (raw_mem W (A₀).carrier_mem hn ht d.em) ht,rfl,B₀,d.bm,
    d.schedule,Ω,d.power.1,d.power,S,d.rm,c,Γ,d.code,d.steps,rfl,rfl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
