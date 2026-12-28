import IU1772JumpsNames
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles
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
variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
variable (B : GroundZF M)
local notation "P₀" => Bank.site (Data.bank d₀) hi

theorem filter_sub {P : InternalForcing M} {G : Set P.Conditions} :
    filterSet P G ⊆ P.carrier := by
  intro x m
  rw [filterSet,mem_range] at m
  obtain ⟨v,rfl⟩ := m
  exact v.val.property

include B hi lbl in
theorem preparation_in (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    ∃ Gp : Set (P₀).Conditions, Generic P₀ Gp ∧ filterSet P₀ Gp ∈ extension b₀.forcing G := by
  have W := d₀.space
  by_cases m : i ∈ S
  · have k := to_stop d₀ hi b₀ (pool_index W h d₀.supports d₀.incidences sr).1 m
    exact ⟨_,k.2 G g,site_filter b₀ hi P₀ B g d₀.dom⟩
  have hn := W.down d₀.bound lbl.1
  have ht := W.down d₀.bound lbl.2.1
  obtain ⟨_,hy⟩ := W.power (W.prod ht ht)
  obtain ⟨_,_,_,_,d,_,k⟩ := to_signed d₀ om o hi lbl hn ht hy b₀ sr m f
  have q := k.2 G g
  have gp := projected W P₀ _ d d.em (fun _ a => a) d.ord q
  have fm := front_mem W P₀ _ d d.em B q
  exact ⟨_,gp,subset_lift B g q (site_filter b₀ hi _ B g (W.down d₀.dom hi))
    (P₀).carrier_mem fm filter_sub⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
