import IU1772StackSlices
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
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
theorem accumulation_count (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (hm : H ∈ M) (sub : H ⊆ D) (lim : Limit H)
    (rm : r ∈ M) (ir : Infinite M r) (u : Early L V T E H r) (ac : Accum L V T E H r)
    (ir' : Infinite (extension b₀.forcing G) r)
    (sm : s ∈ M) (rs : Next M r s) (is₁ : Infinite (extension b₀.forcing G) s) :
    PowerSize (extension b₀.forcing G) r s := by
  have W := d₀.space
  have U := generic_space B g
  have inc := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have fm := filterSet_mem_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  obtain ⟨Z,d⟩ := label_codes d₀ om o h b₀ sr f hm sub lim rm ir u
  obtain ⟨K,pk⟩ := W.power (W.prod hm rm)
  obtain ⟨i,k,_⟩ := lim.1
  obtain ⟨_,_,_,l⟩ := d₀.labels (sub k)
  have dr := u _ k _ _ _ l (d₀.true_labels (sub k) l).1
  have hr : H ⊆ r := fun _ m => ir.1.1.1 _ dr _ (sub m)
  have sz := count_power W h om o rm ir rs ⟨hm,identity_below W hm hr⟩
    ⟨rm,identity_below W rm (fun _ m => m)⟩ pk
  have b := lift_injection inc sz.2
  have ix := indexed_below U (self_index U (inc sm) is₁) (inc pk.1) b
  obtain ⟨A',pr⟩ := U.power (inc rm)
  refine sized W h U inc rm ir sm rs pr
    (compose_injections U pr.1 ix.1 (inc sm) ?_ b)
  exact encode_all U inc hm rm d₀.values b₀.res fm d d₀.scale.1.1 sub ac pr pk ix
    (fun _ m => old_code d₀ om o B h b₀ sr f g hm sub lim rm u d ir' ((pr.2 _).mp m).1)

include B in
theorem away (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M)
    (rm : r ∈ extension b₀.forcing G) (ir : Infinite (extension b₀.forcing G) r)
    (k : ¬ RangeAt D V r) :
    let N := extension b₀.forcing G
    ∃ s ∈ M, Next M r s ∧ Regular N s ∧ Next N r s ∧ PowerSize N r s := by
  intro N
  have m := no_new_ordinals (height b₀.forcing B z) rm ir.1.1
  have q : Infinite M r := ⟨ground_initial_of_initial b₀.forcing B g ir.1,ir.2⟩
  obtain ⟨s,sm,rs,nx,re,v⟩ := (powers_away_from_limits d₀ om o B h b₀ sr f g z).2 _ rm ir k
  refine ⟨s,sm,rs,re,nx,?_⟩
  rcases v with p|⟨H,hm,sub,lim,u,ac⟩
  · exact p
  exact accumulation_count d₀ om o B h b₀ sr f g hm sub lim m q u ac ir sm rs (next_inf ir nx)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
