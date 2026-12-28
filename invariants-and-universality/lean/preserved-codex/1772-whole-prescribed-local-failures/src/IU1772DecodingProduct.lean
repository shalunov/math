import IU1772DecodingConflict
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words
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
include gen B in
theorem stopped_obstruction {P Q : InternalForcing M} {G' : Set P.Conditions} {H' : Set Q.Conditions}
    (gp : Generic P G') (g₁ : Generic Q H') (sm : SmallIn M n P.carrier)
    (fm : filterSet P₀ G ∈ extension Q H') (h : Hyp M D L) (c : Capacity M n t e)
    (ac : Indexing N₀) (a₁ : Indexing N₁) (re : Regular (extension Q H') e)
    (read : ∀ Y' ∈ extension Q H', ∃ H ∈ N₁, ∀ x ∈ t, ∀ y ∈ t,
      pair x y ∈ Y' ↔ ∃ p ∈ G', pair (pair x y) p.val ∈ H) :
    ¬ ∃ U ∈ extension Q H', Universal (extension Q H') t U := by
  rintro ⟨U,um,host⟩
  have W := d₀.space
  have nm := c.lower.idx.1
  have tm := c.lower.tm
  have cm := P.carrier_mem
  have nt := c.upper.reg.1.1.1 _ c.lower.nt
  have idn := identity_below W nm (b := n) (fun _ l => l)
  have ct := (boxes W c cm sm).1
  obtain ⟨H,hm,y⟩ := read _ um
  have b := (show Fits M t (prod t t) from ⟨W.prod tm tm,c.upper.sq⟩).prod W tm c.upper.sq
    (show Fits M t P.carrier from ⟨cm,ct⟩)
  obtain ⟨K,km,R,rm,br,r,hr⟩ := bits d₀ hi lbl gen B h c ac b.1 b.2 hm
  obtain ⟨I,im,ie,l,k,F,m,u,v⟩ := word_embedding d₀ hi lbl gen B g₁ fm c ac re rm br host
  obtain ⟨D',d,f⟩ := read _ m
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  have s : n ⊆ I ∪ n := fun _ a => mem_union.mpr (.inr a)
  obtain ⟨A,am,one,a⟩ := repack (P := P) (G := G') (generic_space B gen) (sub nm)
    (sub cm) (a₁ _ (sub tm)) d u.1 s (fun _ w => f _ (nt _ w))
  have cn : Below M P.carrier n := by
    obtain ⟨i,hi,_,w⟩ := sm
    have mi := W.down nm hi
    exact compose_injections W cm mi nm w (identity_below W mi (c.lower.reg.1.1.1 _ hi))
  have p := (show Fits M n n from ⟨nm,idn⟩).prod W nm c.lower.sq
    (show Fits M n P.carrier from ⟨cm,cn⟩)
  obtain ⟨Z,zm,S,ss,bs,w,b'⟩ := probes d₀ hi lbl gen B h c ac p.1 p.2 tm am
  have ex : ∃ j ∈ I, j ∉ S := by
    by_contra! no
    have o := (upper_next d₀ hi lbl gen B h c).2.1
    have V₀ := generic_space B gu₀
    have tr := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
    exact o.2 _ c.lower.nt (compose_injections V₀ (tr tm) im (tr nm) k
      (restrict_below V₀ im ss (tr nm) (fun _ z => no _ z) bs))
  obtain ⟨j,ji,out⟩ := ex
  have je := ie ji
  obtain ⟨j₀,jr,_⟩ := l _ ji
  obtain ⟨x,xf,_⟩ := u.1.2 j (mem_union.mpr (.inl ji))
  have xt := (pair_mem_prod.mp (u.1.1 xf)).2
  have tot (z) (zn : z ∈ n) : ∃ y ∈ t, pair z y ∈ F := by
    obtain ⟨y,j,_⟩ := u.1.2 _ (s zn)
    exact ⟨_,(pair_mem_prod.mp (u.1.1 j)).2,j⟩
  obtain ⟨q,_,law⟩ := descent d₀ hi lbl gen B h c je gp sm xt hm am (y _ xt) a tot
    (fun z zn y yt => v _ ji z zn x xt y yt xf)
  exact conflict d₀ hi lbl gen B h c je j₀ cm P.order_mem q.property xt km zm r w jr out
    hr (fun _ x _ y => exact_selection one (b' _ x) y) law
end MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
end
