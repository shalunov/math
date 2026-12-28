import IU1772SiteFamilyExact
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
variable (d₀ : Data M D L V T E J X Y)
variable (B : GroundZF M) (om : O ∈ M) (o : Digits O) (am : A ∈ M)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Loc" => Location (Data.space d₀) φ L V T E Res Allowed Ord₀ O A
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A

include B am in
theorem location_exists (h : Hyp M D L) (z : CollectionZF M) (ol : O ⊆ L)
    (sr : Pow M (prod L (prod L L)) Ξ)
    (su : Pow M (pool X Y Ξ) U) (sk : Pow M (prod (pool X Y Ξ) (pool X Y Ξ)) K)
    (hi : i ∈ D) :
    ∃ Z ∈ M, ∃ R ∈ M, pair Z R ∈ prod U K ∧ Loc i Z R := by
  have W := d₀.space
  obtain ⟨n,t,e,l⟩ := d₀.labels hi
  have nm := W.down d₀.bound l.1
  have tm := W.down d₀.bound l.2.1
  obtain ⟨Y',py⟩ := W.power (W.prod tm tm)
  obtain ⟨Z,zm,R,rm,q⟩ := SiteCode.site_exists d₀ hi l B nm tm py om o am h z ol
  have p := (location_iff d₀ hi l).mpr q
  obtain ⟨a,b⟩ := location_bounds d₀ hi l nm tm py sr p
  exact ⟨Z,zm,R,rm,pair_mem_prod.mpr ⟨(su.2 _).mpr ⟨zm,a⟩,(sk.2 _).mpr ⟨rm,b⟩⟩,p⟩

include B am in
theorem family_exists (h : Hyp M D L) (z : CollectionZF M) (ol : O ⊆ L)
    (sm : S ∈ M) (sr : Pow M (prod L (prod L L)) Ξ) :
    ∃ F ∈ M, Fam F := by
  have W := d₀.space
  have ip := pool_index W h d₀.supports d₀.incidences sr
  have iq := Indexed.product W h ip ip
  obtain ⟨U,su⟩ := W.power ip.1
  obtain ⟨K,sk⟩ := W.power iq.1
  have ib := Indexed.product W h (Indexed.power W h ip su) (Indexed.power W h iq sk)
  obtain ⟨F,fm,_,k⟩ := select_family W B φ (diff_mem W d₀.dom sm) d₀.bound d₀.values
    d₀.table.tau.1 d₀.table.eta.1 d₀.res d₀.bank.allowed d₀.bank.leBank om am o ib
    (fun _ i => location_exists d₀ B om o am h z ol sr su sk (mem_sdiff.mp i).1)
  exact ⟨F,fm,k⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
end
