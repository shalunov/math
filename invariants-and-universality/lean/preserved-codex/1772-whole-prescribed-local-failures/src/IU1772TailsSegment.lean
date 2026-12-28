import IU1772TailsScale
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
include d₀ om o in
theorem cut_index (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ)
    (hm : H ∈ M) (hs : H ⊆ D) : Indexed M (b₀.left hm hs).carrier := by
  have W := d₀.space
  obtain ⟨r,rl,_⟩ := h.singular.2
  obtain ⟨i,hi,_,_,_,_⟩ := d₀.scale.1.2.2 _ rl
  obtain ⟨_,_,_,l⟩ := d₀.labels hi
  obtain ⟨dn,_⟩ := d₀.true_labels hi l
  have d := indexed_part W (base_index W h) d₀.ordinal (d₀.ordinal.1 _ l.1 _ dn)
  exact bank_index h (range_index d₀ om o h sr) (Indexed.sub W d hm hs) (b₀.narrow hm hs)

theorem segment (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (hm : H ∈ M) (hs : H ⊆ D) (nm : n ∈ M)
    (sub : ∀ j ∈ H, ∀ a b c, Labels L V T E j a b c → n ⊆ a) :
    ClosedAt (b₀.left hm hs) n := by
  apply bank_closed (b₀.narrow hm hs) (range_index d₀ om o h sr) nm
  intro j m
  have u := hs m
  obtain ⟨a,b,c,l⟩ := d₀.labels u
  have cl := (mixed_site u d₀ om o l h b₀ sr f).1
  exact fun I k => cl I (sub _ m a b c l k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
