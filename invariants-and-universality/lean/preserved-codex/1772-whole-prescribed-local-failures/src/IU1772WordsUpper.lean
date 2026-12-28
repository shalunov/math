import IU1772RegionsProduct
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

theorem upper_filter (V₁ : Space N) (sub : M ⊆ N) (fm : filterSet P₀ G ∈ N) : F₀ ∈ N := by
  have um := sub (U₀).carrier_mem
  let v := two fm um
  obtain ⟨A,m,r⟩ := select V₁ um v
    (Test.someIn V₁ (parameter v 0) (Test.pairIs V₁ input.up.up Slot.new Slot.new.up).ex)
  have eq : F₀ = A := by
    apply ZFSet.ext
    intro q
    rw [r]
    constructor
    · intro h
      obtain ⟨p,rfl⟩ := mem_range.mp h
      obtain ⟨s,hs,b,eq⟩ := p.property
      have sm := V₁.down fm ((mem_filterSet P₀ G s).mpr hs)
      rw [eq] at sm
      exact ⟨p.val.property,_,(mem_filterSet P₀ G s).mpr hs,b,
        V₁.down (V₁.down sm (mem_pair.mpr (Or.inr rfl))) (mem_pair.mpr (Or.inr rfl)),eq⟩
    rintro ⟨m,p,h,b,_,eq⟩
    obtain ⟨s,rfl⟩ := mem_range.mp h
    exact (mem_filterSet U₀ G₀ ⟨q,m⟩).mpr ⟨s.val,s.property,b,eq⟩
  exact eq.symm ▸ m

include gen B in
theorem upper_regular {P : InternalForcing M} {H' : Set P.Conditions} (g₁ : Generic P H')
    (fm : filterSet P₀ G ∈ extension P H') (re : Regular (extension P H') e) :
    Regular N₀ e := by
  have m := d₀.space.down d₀.bound lbl.2.2.1
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have sub₁ := ground_subset_extension P (B.basic.checkFragment P) g₁
  have u := upper_filter d₀ hi lbl (G := G) (generic_space B g₁) sub₁ fm
  rcases reg_or_drop (generic_space B gu₀) (sub m) re.1.1 with l|⟨I,k,_,⟨f,fm',a⟩,_⟩
  · exact l
  have y := subset_lift B g₁ gu₀ u (d₀.space.prod (d₀.space.down m k) m) fm' a.1.1
  exact (re.2.2.2 _ k ⟨_,y,a⟩).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Words
end
