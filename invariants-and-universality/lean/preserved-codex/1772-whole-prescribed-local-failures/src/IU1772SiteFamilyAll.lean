import IU1772SiteFamilyRecover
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
variable (d₀ : Data M D L V T E J X Y) (B : GroundZF M)
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y

include B in
theorem families (h : Hyp M D L) (z : CollectionZF M) :
    ∃ O, ∃ om : O ∈ M, ∃ o : Digits O, O ⊆ L ∧
      ∃ A ∈ M, (∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A) ∧
        ∃ Ξ, Pow M (prod L (prod L L)) Ξ ∧ Indexed M (pool X Y Ξ) ∧
          ∀ S ∈ M, ∃ F ∈ M, Family d₀.space (StationCode.code d₀.space om o)
            (D \ S) L V T E (reservoir X Y) Allowed Ord₀ O A F := by
  have W := d₀.space
  obtain ⟨r,rl,_⟩ := h.singular.2
  obtain ⟨i,hi,_,_,_,_⟩ := d₀.scale.1.2.2 _ rl
  obtain ⟨n,_,_,l⟩ := d₀.labels hi
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi l
  have nm := W.down d₀.bound l.1
  have high : High n n := fun _ k => larger W d₀.dom dn hi nm rn k
  obtain ⟨O,om,o,p⟩ := digits W nm rn.1.1 high dn
  have ol : O ⊆ L := fun _ m => d₀.ordinal.1 _ l.1 _ (p m)
  obtain ⟨A,am,lang⟩ := fixed_language W om o
  obtain ⟨Ξ,sr⟩ := W.power (W.prod d₀.bound (W.prod d₀.bound d₀.bound))
  exact ⟨O,om,o,ol,A,am,lang,Ξ,sr,pool_index W h d₀.supports d₀.incidences sr,
    fun _ m => family_exists d₀ B om o am h z ol m sr⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
end
