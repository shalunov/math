import IU1772RectanglesIsolate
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

include d₀ hi lbl in
theorem tau_index (hj : j ∈ D) (l : Labels L V T E j a t c) : i = j := by
  obtain ⟨dn,rn,nt,_⟩ := d₀.true_labels hi lbl
  rcases (rn.1.1.sub dn).2.2 i hi j hj with k|k|k
  · have at' := (d₀.true_labels hj l).2.2.1
    exact (mem_irrefl t (at'.2.1.1.1 _ at'.1 _ (spaced d₀ hj l hi lbl k).2.1)).elim
  · exact k
  exact (mem_irrefl t (nt.2.1.1.1 _ nt.1 _ (spaced d₀ hi lbl hj l k).2.1)).elim

include B hi lbl in
theorem exact_tau (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (P : InternalForcing M) (jm : j ∈ M) (k : MixedBank.Projects b₀ hi j P) :
    Regular (extension b₀.forcing G) t ↔
      Regular (extension P (MixedBank.projection b₀ hi P j G)) t := by
  have m := d₀.space.down d₀.bound lbl.2.1
  have nt := (d₀.true_labels hi lbl).2.2.1
  have rt := ground_successor d₀.space h om o m (site_infinite d₀ hi lbl).1 nt
  have gp := k.2 G g
  constructor
  · intro r
    have u := ground_subset_extension P (B.basic.checkFragment P) gp
    rcases reg_or_drop (generic_space B gp) (u m) rt.1.1 with l|⟨I,t₀,_,⟨a,am,c⟩,_⟩
    · exact l
    have l := subset_lift B g gp (site_filter b₀ hi P B g jm)
      (d₀.space.prod (d₀.space.down m t₀) m) am c.1.1
    exact (r.2.2.2 _ t₀ ⟨_,l,c⟩).elim
  intro reg
  have u := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  rcases reg_or_drop (generic_space B g) (u m) rt.1.1 with r|⟨I,v⟩
  · exact r
  obtain ⟨a,ha,b,c,d,l,_,rfl,sm,inc,_,w,co⟩ := drop_exact d₀ om o B h b₀ sr f g m rt v
  have eq := tau_index d₀ hi lbl ha l
  subst a
  exact (reg.2.2.2 _ (d₀.true_labels hi l).2.2.1.1
    (isolate d₀ om o hi l B h b₀ sr f g P jm k sm inc w co)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
