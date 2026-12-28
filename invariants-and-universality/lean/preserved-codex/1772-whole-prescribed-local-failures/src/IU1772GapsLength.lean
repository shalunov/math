import IU1772GapsEarly
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem regular_count (h : Hyp M D L) (b₀ : Bank M H U A R)
    (hi : i ∈ D) (di : D ∈ I) (im : I ∈ M) (ri : Regular M I) (k : H ∈ I)
    (iu : Indexed M U) (all : ∀ j ∈ H, Below M (fiber U A j) I) :
    Below M b₀.forcing.carrier I := by
  have W := b₀.space
  have a := high_index W im ri di hi
  have q := indexed_part W a ri.1.1 k
  have u : Fits M I H := ⟨b₀.dom,identity_below W b₀.dom (ri.1.1.1 _ k)⟩
  have p := u.prod W im (square W h a ri di hi)
    (show Fits M I I from ⟨im,identity_below W im (fun _ m => m)⟩)
  have s := short_count W h a ri di hi p.1 p.2
  have b := indexed_below W a (short_mem W im p.1) s
  have z := Heads.count b₀ h iu a all b (fun _ m f => short_iff.mpr
    ⟨f.1,m,H,k,ri.1.1.sub k,graph_size W q m f⟩)
  exact compose_injections W b₀.forcing.carrier_mem b.1 im z s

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
variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
include hi lbl in
theorem limit_size (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (im : i ∈ M) (sub : i ⊆ D) (lim : Limit i)
    (m : I ∈ M) (r : Regular M I) (k : Early L V T E i I) :
    D ∈ I ∧ Below M (b₀.left im sub).carrier I := by
  obtain ⟨j,ji,_⟩ := lim.1
  obtain ⟨_,_,_,p⟩ := d₀.labels (sub ji)
  have d := k _ ji _ _ _ p (d₀.true_labels (sub ji) p).1
  refine ⟨d,regular_count h (b₀.narrow im sub) hi d m r (r.1.1.1 _ d _ hi)
    (range_index d₀ om o h sr) ?_⟩
  intro u l
  obtain ⟨_,_,_,a⟩ := d₀.labels (sub l)
  exact fiber_fits d₀ om o (sub l) a h b₀ sr f m
    (r.1.1.1 _ (limit_early d₀ hi lbl lim k l a))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
