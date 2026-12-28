import IU1772DecodingProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.LocalTable
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding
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
variable (am : A ∈ M) (ol : O ⊆ L)
    (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)

variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
include B hi lbl in

theorem stopped_negative (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (ac : Indexing M) (si : i ∈ S) :
    let N := extension b₀.forcing G
    ¬ ∃ U ∈ N, Universal N t U := by
  intro N
  have W := d₀.space
  have im := W.down d₀.dom hi
  have hn := W.down d₀.bound lbl.1
  have tm := W.down d₀.bound lbl.2.1
  obtain ⟨_,py⟩ := W.power (W.prod tm tm)
  obtain ⟨c,_,_⟩ := bank_size d₀ hi lbl hn tm py h
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have s := (rn.1.1.sub dn).1 _ hi
  have hi' := next_index d₀ hi lbl
  have sm := W.down d₀.dom hi'
  have inc := (rn.1.1.sub dn).1 _ hi'
  obtain ⟨v,w,y,l⟩ := d₀.labels hi'
  have k := (spaced d₀ hi' l hi lbl (mem_insert _ _)).2.1
  have a := at_cut d₀ om o hi' l B h b₀ sr f g sm inc
  have pr := to_stop d₀ hi b₀ (pool_index W h d₀.supports d₀.incidences sr).1 si
  have gp := pr.2 G g
  have gu := upper_generic d₀ hi lbl gp
  have up := extension_indexing B gu ac om o
  have st := extension_indexing B gp ac om o
  have re := eta_regular d₀ om o hi lbl B h b₀ sr f g
  have fm := site_filter b₀ hi (d₀.bank.site hi) B g d₀.dom
  refine Decoding.stopped_obstruction d₀ hi lbl gp B (b₀.project_generic im s g) g
    (head_size d₀ om o hi lbl h b₀ sr f im s) fm h c up st re ?_
  intro Y' ym
  have tt := W.prod tm tm
  have sub := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have m := inter_mem (generic_space B g) ym (sub tt)
  have w₀ := (a.2.2.2.1 _ tt ⟨t,k,nt.2.1.1,c.upper.sq⟩ _
    (fun _ x => (mem_inter.mp x).2)).mpr m
  obtain ⟨U,um,r₀⟩ := read_over_site b₀ hi im s sm inc (d₀.bank.site hi) B g d₀.dom pr tt w₀
  refine ⟨_,um,?_⟩
  intro x hx y hy
  have m := pair_mem_prod.mpr (And.intro hx hy)
  exact ((mem_inter.trans (and_iff_left m)).symm.trans (r₀ _ m))
end MixedBV.Ground.Relative.Native.Signed.Fusion.LocalTable
end
