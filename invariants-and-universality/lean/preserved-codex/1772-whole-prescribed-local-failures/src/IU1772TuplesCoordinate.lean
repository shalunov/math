import IU1772TuplesUniversal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories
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

theorem lift_site (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (c : Capacity M n t e) (P : InternalForcing M) (pr : MixedBank.Projects b₀ hi i P)
    (ns : NoShort M (extension P (MixedBank.projection b₀ hi P i G)) n)
    (hm : H ∈ extension P (MixedBank.projection b₀ hi P i G))
    (u : Universal (extension P (MixedBank.projection b₀ hi P i G)) t H) :
    let N := extension b₀.forcing G
    ∃ U ∈ N, Universal N t U ∧ Minimum N .unrestricted t {∅} := by
  intro N
  have W := d₀.space
  have gp := pr.2 G g
  have im := W.down d₀.dom hi
  have tm := c.upper.idx.1
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have s := (rn.1.1.sub dn).1 _ hi
  have hi' := next_index d₀ hi lbl
  have sm := W.down d₀.dom hi'
  have inc := (rn.1.1.sub dn).1 _ hi'
  obtain ⟨v,w,y,l⟩ := d₀.labels hi'
  have k := (spaced d₀ hi' l hi lbl (mem_insert _ _)).2.1
  have a := at_cut d₀ om o hi' l B h b₀ sr f g sm inc
  obtain ⟨p,_⟩ := (b₀.project_generic im s g).nonempty
  refine by_tuples W (generic_space B gp) (generic_space B g)
    (ground_subset_extension P (B.basic.checkFragment P) gp)
    (ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g)
    ns h dn hi c (b₀.left im s).carrier_mem (head_size d₀ om o hi lbl h b₀ sr f im s)
    ⟨_,p.property⟩ (cut_filter b₀ im s B g) ?_ ?_ ?_ hm u
  · intro x t'
    obtain ⟨q,rfl⟩ := mem_range.mp t'
    exact q.val.property
  · exact fun _ m _ n j => subset_lift B g gp (site_filter b₀ hi P B g im) m n j
  intro R rm z
  have tt := W.prod tm tm
  have w₀ := (a.2.2.2.1 _ tt ⟨t,k,nt.2.1.1,c.upper.sq⟩ R
    (fun _ x => mem_prod.mpr (z.1 _ x))).mpr rm
  obtain ⟨Y',ym,r₀⟩ := read_over_site b₀ hi im s sm inc P B g im pr tt w₀
  refine ⟨_,ym,?_⟩
  intro x hx y hy
  rw [r₀ _ (pair_mem_prod.mpr ⟨hx,hy⟩)]
  constructor
  · rintro ⟨q,m,b⟩
    exact ⟨_,(mem_filterSet _ _ q).mpr m,b⟩
  rintro ⟨q,m,b⟩
  obtain ⟨p',rfl⟩ := mem_range.mp m
  exact ⟨_,p'.property,b⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
end
