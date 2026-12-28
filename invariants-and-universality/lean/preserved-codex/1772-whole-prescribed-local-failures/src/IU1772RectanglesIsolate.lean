import IU1772RectanglesFilter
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
variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
variable (B : GroundZF M)

include B hi lbl in
theorem isolate (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (P : InternalForcing M) (jm : j ∈ M) (k : MixedBank.Projects b₀ hi j P)
    (sm : insert i i ∈ M) (inc : insert i i ⊆ D)
    (w : Code (b₀.left sm inc)) (co : Cofinal n t (w.get (b₀.project sm inc '' G))) :
    ∃ y ∈ extension P (MixedBank.projection b₀ hi P j G), Cofinal n t y := by
  have W := d₀.space
  obtain ⟨dn,rn,nt,_⟩ := d₀.true_labels hi lbl
  have im := W.down d₀.dom hi
  have s := (rn.1.1.sub dn).1 _ hi
  have hn := W.down d₀.bound lbl.1
  have ht := W.down d₀.bound lbl.2.1
  have sq := square W h (indexed_part W (base_index W h) d₀.ordinal lbl.1) rn dn hi
  obtain ⟨a,an,_,b⟩ := head_size d₀ om o hi lbl h b₀ sr f im s
  have am := W.down hn an
  have bm := (b₀.left im s).carrier_mem
  have t₀ := compose_injections W bm am hn b (identity_below W am (rn.1.1.1 _ an))
  have r₀ : Fits M n n := ⟨hn,identity_below W hn (fun _ u => u)⟩
  exact cofinal_over_site b₀ hi im s sm inc P B g jm k hn ht ⟨_,nt.1,rfl⟩
    (r₀.prod W hn sq ⟨bm,t₀⟩).2 (w.mem _) co

include B hi lbl in
theorem projected_regular (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (P : InternalForcing M) (jm : j ∈ M) (k : MixedBank.Projects b₀ hi j P)
    (p : Preserves M (extension b₀.forcing G)) :
    Regular (extension P (MixedBank.projection b₀ hi P j G)) t := by
  have m := d₀.space.down d₀.bound lbl.2.1
  have nt := (d₀.true_labels hi lbl).2.2.1
  have rt := ground_successor d₀.space h om o m (site_infinite d₀ hi lbl).1 nt
  have r := (regular_iff d₀ om o B h b₀ sr f g).mp p _ m rt
  have gp := k.2 G g
  have u := ground_subset_extension P (B.basic.checkFragment P) gp
  rcases reg_or_drop (generic_space B gp) (u m) rt.1.1 with l|⟨I,t₀,_,⟨a,am,c⟩,_⟩
  · exact l
  have l := subset_lift B g gp (site_filter b₀ hi P B g jm)
    (d₀.space.prod (d₀.space.down m t₀) m) am c.1.1
  exact (r.2.2.2 _ t₀ ⟨_,l,c⟩).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
