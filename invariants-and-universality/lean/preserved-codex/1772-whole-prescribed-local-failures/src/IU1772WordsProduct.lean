import IU1772WordsGuest
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Words
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => Thin.quotient P₀ U₀ B gu₀
local notation "H₀" => Thin.residual P₀ U₀ B gu₀ G
local notation "ori" => Thin.original P₀ U₀ B gu₀
local notation "F₀" => filterSet U₀ G₀
local notation "F₁" => filterSet P₀ G
theorem word_embedding {P : InternalForcing M} {H' : Set P.Conditions} (g₁ : Generic P H')
    (fm : F₁ ∈ extension P H') (c : Capacity M n t e)
    (ac : Indexing N₀) (re : Regular (extension P H') e)
    (rm : R ∈ N₀) (br : Below N₀ R t) (host : Universal (extension P H') t K) :
    ∃ I ∈ N₀, I ⊆ e ∧ (∀ j ∈ I, Eligible n F₀ j ∧ j ∉ R ∧ j ∉ n) ∧
      Below N₀ t I ∧ ∃ F ∈ extension P H', Injects (I ∪ n) t F ∧
        ∀ j ∈ I, ∀ z ∈ n, ∀ x ∈ t, ∀ y ∈ t, pair j x ∈ F → pair z y ∈ F →
          (Word Q₀ H₀ j z ↔ pair x y ∈ K) := by
  have W := generic_space B g₁
  have sub := ground_subset_extension P (B.basic.checkFragment P) g₁
  have u := upper_filter d₀ hi lbl (G := G) W sub fm
  have z := upper_regular d₀ hi lbl gen B g₁ fm re
  obtain ⟨I,im,s,l,⟨f,m,b⟩,k⟩ := many d₀ hi lbl gen B c ac z rm br
  have em := c.upper.tm
  have tm := c.lower.tm
  have nm := c.lower.idx.1
  have tt := sub tm
  have ii := subset_lift B g₁ gu₀ u em im s
  have fit : Below (extension P H') I t := by
    refine ⟨_,subset_lift B g₁ gu₀ u (d₀.space.prod em tm) m ?_,b⟩
    intro a w
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp (b.1.1 w)
    exact pair_mem_prod.mpr ⟨s hj,hy⟩
  have idx := high_index W (sub em) re c.upper.nt c.lower.nt
  have t₁ := indexed_part W idx re.1.1 c.upper.nt
  have dn := (d₀.true_labels hi lbl).1
  have b' := sum_below W t₁ (lift_injection sub c.upper.sq) c.lower.nt
    (c.upper.reg.1.1.1 _ c.lower.nt _ dn) (fun q => mem_irrefl _ (q ▸ dn))
    ii (sub nm) fit (identity_below W (sub nm) (c.upper.reg.1.1.1 _ c.lower.nt))
  have v := guest_mem W ii (sub nm) fm
  obtain ⟨F,m',inj,embedding⟩ := Localmin.arbitrary W tt host (W.union ii (sub nm))
    v ⟨guest_simple (fun _ j => (l _ j).2.2),b'⟩
  refine ⟨_,im,s,l,k,_,m',inj,?_⟩
  intro j a y d x g w q r z'
  exact (guest_pair d₀ hi lbl gen B a (l _ a).2.2 d).symm.trans
    (embedding _ (mem_union.mpr (.inl a)) _ (mem_union.mpr (.inr d)) _ g _ q r z')
end MixedBV.Ground.Relative.Native.Signed.Fusion.Words
end
