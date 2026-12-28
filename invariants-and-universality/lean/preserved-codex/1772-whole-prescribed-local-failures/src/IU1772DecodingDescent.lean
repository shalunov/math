import IU1772DecodingPick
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
local notation "F₁" => filterSet P₀ G
theorem old_word (je : j ∈ e) (c : Capacity M n t e) :
    ∃ Y' ∈ N₁, ∀ z ∈ n, z ∈ Y' ↔ Word Q₀ H₀ j z := by
  have W := generic_space B gen
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  have gm := filterSet_mem_extension P₀ (B.basic.checkFragment P₀) gen
  let v := two gm (sub (d₀.space.down c.upper.tm je))
  obtain ⟨Y',m,r⟩ := select W (sub c.lower.idx.1) v
    (Test.someIn W (parameter v 0) (writesTest W (parameter v 1).up input.up Slot.new))
  refine ⟨_,m,?_⟩
  intro z zn
  rw [r,and_iff_right zn]
  constructor
  · rintro ⟨p,h,w⟩
    obtain ⟨q,rfl⟩ := mem_range.mp h
    exact ⟨⟨_,fiber_condition d₀ hi lbl gen B q.val q.property⟩,q.property,w⟩
  rintro ⟨q,k,w⟩
  exact ⟨_,(mem_filterSet _ _ (ori q)).mpr k,w⟩

variable {P : InternalForcing M} {G' : Set P.Conditions}
theorem descent (h : Hyp M D L) (c : Capacity M n t e) (je : j ∈ e)
    (gp : Generic P G') (sm : SmallIn M n P.carrier) (xt : x ∈ t)
    (hm : H ∈ N₁) (lm : U ∈ N₁)
    (graph : ∀ y ∈ t, pair x y ∈ K ↔ ∃ p ∈ G', pair (pair x y) p.val ∈ H)
    (probe : ∀ z ∈ n, ∀ y ∈ t, pair z y ∈ F ↔ ∃ q ∈ G', pair (pair z q.val) y ∈ U)
    (total : ∀ z ∈ n, ∃ y ∈ t, pair z y ∈ F)
    (law : ∀ z ∈ n, ∀ y ∈ t, pair z y ∈ F → (Word Q₀ H₀ j z ↔ pair x y ∈ K)) :
    ∃ a ∈ G', ∀ z ∈ n, Word Q₀ H₀ j z ↔ ∃ r ∈ P.carrier,
      pair r a.val ∈ P.orderCode ∧ Joint P.carrier P.orderCode t H U x z r := by
  have W := generic_space B gen
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  have idx := c.lower.idx
  have o := c.lower.reg.1.1
  have ns := no_short B idx.1 o (site_index d₀ hi h) (site_closed d₀ hi lbl h) gen
  obtain ⟨A,am,read⟩ := old_word d₀ hi lbl gen B je c
  have get (z) (zn : z ∈ n) : z ∈ A ↔ ∃ p ∈ G', ∃ q ∈ G', ∃ y ∈ t,
      pair (pair x y) p.val ∈ H ∧ pair (pair z q.val) y ∈ U := by
    rw [read _ zn]
    constructor
    · intro k
      obtain ⟨y,m,b⟩ := total _ zn
      obtain ⟨p,d,v⟩ := (graph _ m).mp ((law _ zn _ m b).mp k)
      obtain ⟨q,u,a⟩ := (probe _ zn _ m).mp b
      exact ⟨_,d,_,u,_,m,v,a⟩
    rintro ⟨p,d,q,u,y,m,v,a⟩
    exact (law _ zn _ m ((probe _ zn _ m).mpr ⟨_,u,a⟩)).mpr ((graph _ m).mpr ⟨_,d,v⟩)
  obtain ⟨p,k,r⟩ := Decoding.common d₀.space W sub ns gp sm idx o c.lower.tm hm lm xt am get
  exact ⟨_,k,fun z l => (read z l).symm.trans (r z l)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
end
