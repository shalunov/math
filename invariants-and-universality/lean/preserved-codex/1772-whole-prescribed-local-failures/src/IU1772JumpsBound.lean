import IU1772JumpsPreparation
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
include B hi lbl in
theorem at_jump (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (c : Capacity M n t e) (p : Pow (extension b₀.forcing G) t Z) :
    Below (extension b₀.forcing G) Z e := by
  have W := d₀.space
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have hi' := next_index d₀ hi lbl
  have sm := W.down d₀.dom hi'
  have inc := (rn.1.1.sub dn).1 _ hi'
  obtain ⟨v,w,u,l⟩ := d₀.labels hi'
  have k := (spaced d₀ hi' l hi lbl (mem_insert _ _)).2.1
  have a := at_cut d₀ om o hi' l B h b₀ sr f g sm inc
  have tm := W.down d₀.bound lbl.2.1
  have em := W.down d₀.bound lbl.2.2.1
  have y := identity_below W tm (b := t) (fun _ z => z)
  have cc := inclusive_cc hi d₀ om o lbl h b₀ sr f sm inc
  have sub := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have re := eta_regular d₀ om o hi lbl B h b₀ sr f g
  have fit := Heads.through d₀ om o hi lbl h b₀ sr f sm inc
  refine nice_read B h dn hi c te ⟨(b₀.left sm inc).carrier_mem,fit⟩ cc a.1 ⟨tm,y⟩ (generic_space B g) sub
    (cut_filter b₀ sm inc B g) (high_index (generic_space B g) (sub em) re te.1 nt.1) p ?_
  intro z hz
  obtain ⟨zm,zs⟩ := (p.2 z).mp hz
  exact (a.2.2.2.1 _ tm ⟨t,k,nt.2.1.1,y⟩ z zs).mpr zm
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
