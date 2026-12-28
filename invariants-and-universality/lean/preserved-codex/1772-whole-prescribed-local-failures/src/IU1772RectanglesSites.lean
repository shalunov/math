import IU1772RectanglesBranches
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps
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
variable (B : GroundZF M)
include B in
theorem preservation_sites (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    Preserves M (extension b₀.forcing G) ↔
    (∀ i, ∀ hi : i ∈ D, i ∉ S → ∀ n t e, Labels L V T E i n t e →
      ∃ Q : InternalForcing M, MixedBank.Projects b₀ hi i Q ∧
        let Gq := MixedBank.projection b₀ hi Q i G
        Generic Q Gq ∧ Preserves M (extension Q Gq) ∧ ¬ Forbidden B Q Gq) := by
  constructor
  · intro p i hi out n t e l
    have hn := d₀.space.down d₀.bound l.1
    have ht := d₀.space.down d₀.bound l.2.1
    obtain ⟨_,hy⟩ := d₀.space.power (d₀.space.prod ht ht)
    obtain ⟨_,_,_,_,_,_,a,m,_,k,_,w⟩ :=
      (branches d₀ om o hi l B hn ht hy h b₀ sr f g).2 out
    have r := transferred p ht (ground_successor d₀.space h om o ht
      (site_infinite d₀ hi l).1 (d₀.true_labels hi l).2.2.1)
    exact ⟨_,a,m,k.mp r,w.mp r⟩
  intro all
  apply (regular_iff d₀ om o B h b₀ sr f g).mpr
  intro r rm rr
  have u := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  rcases reg_or_drop (generic_space B g) (u rm) rr.1.1 with r₁|⟨I,v⟩
  · exact r₁
  obtain ⟨i,hi,n,t,e,l,_,rfl,_⟩ := drop_exact d₀ om o B h b₀ sr f g rm rr v
  by_cases si : i ∈ S
  · exact stopped_regular d₀ om o hi l B h b₀ sr f g si
  obtain ⟨Q,k,_,p,_⟩ := all i hi si n r e l
  exact (exact_tau d₀ om o hi l B h b₀ sr f g Q (d₀.space.down d₀.dom hi) k).mpr
    (transferred p rm rr)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
