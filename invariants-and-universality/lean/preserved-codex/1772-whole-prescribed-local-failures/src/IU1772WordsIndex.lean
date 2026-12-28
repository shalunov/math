import IU1772WordsUpper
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

theorem large_domain (W : Space N) (ac : Indexing N)
    (rm : r ∈ N) (tm : t ∈ N) (em : e ∈ N) (re : Regular N e)
    (rt : r ∈ t) (te : t ∈ e) (rm' : R ∈ N) (br : Below N R t)
    (ym : Y ∈ N) (ys : Y ⊆ e) (large : ∀ d ∈ e, ∃ j ∈ Y, j ∉ d) :
    ∃ A ∈ N, A ⊆ Y ∧ (∀ j ∈ A, j ∉ R ∧ j ∉ r) ∧ Below N A t ∧ Below N t A := by
  have o := re.1.1
  have le : SmallIn N e R := ⟨_,te,o.sub te,br⟩
  have lr : SmallIn N e r :=
    ⟨_,o.1 _ te _ rt,o.sub (o.1 _ te _ rt),identity_below W rm (fun _ h => h)⟩
  have u := small_union W em re rm' rm le lr
  have m := diff_mem W ym (W.union rm' rm)
  rcases alternatives W (ac _ tm) (o.sub te) (ac _ m) with ⟨f,fm,h⟩|s
  · have b := collect_mem W m tm fm
    refine ⟨_,b,fun _ l => (mem_sdiff.mp (collect_iff.mp l).1).1,?_,?_,?_⟩
    · intro j l
      have k := (mem_sdiff.mp (collect_iff.mp l).1).2
      exact ⟨fun a => k (mem_union.mpr (.inl a)),fun a => k (mem_union.mpr (.inr a))⟩
    · exact section_below W (ac _ tm) b fm ⟨⟨fun z k => by
        obtain ⟨i,w,j,v,rfl⟩ := mem_prod.mp (h.1.1 k)
        exact pair_mem_prod.mpr ⟨w,collect_iff.mpr ⟨v,i,w,k⟩⟩,h.1.2⟩,
        fun _ k => (collect_iff.mp k).2⟩
    exact ⟨_,fm,⟨fun z k => by
      obtain ⟨i,w,j,v,rfl⟩ := mem_prod.mp (h.1.1 k)
      exact pair_mem_prod.mpr ⟨w,collect_iff.mpr ⟨v,i,w,k⟩⟩,h.1.2⟩,h.2⟩
  obtain ⟨i,k,l,b⟩ := s
  have z := small_union W em re (W.union rm' rm) m u
    ⟨i,o.1 _ te _ k,l,b⟩
  have sm := small_sub W em z ym (by
    intro j h
    by_cases a : j ∈ R ∪ r
    · exact mem_union.mpr (.inl a)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨h,a⟩)))
  obtain ⟨d,k,p⟩ := small_bound W (ac _ em) re ym ys sm
  obtain ⟨j,h,f⟩ := large _ k
  exact (f (p h)).elim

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
theorem many (c : Capacity M n t e) (ac : Indexing N₀) (re : Regular N₀ e)
    (rm : R ∈ N₀) (b : Below N₀ R t) :
    ∃ A ∈ N₀, A ⊆ e ∧ (∀ j ∈ A, Eligible n F₀ j ∧ j ∉ R ∧ j ∉ n) ∧
      Below N₀ A t ∧ Below N₀ t A := by
  have W := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have nm := sub c.lower.idx.1
  have gm := filterSet_mem_extension U₀ (B.basic.checkFragment U₀) gu₀
  let v := two nm gm
  obtain ⟨Y',m,k⟩ := select W (sub c.upper.tm) v
    (eligibleTest W (parameter v 0) (parameter v 1) input)
  obtain ⟨A,am,s,l,r⟩ := large_domain W ac nm (sub c.lower.tm) (sub c.upper.tm) re
    c.lower.nt c.upper.nt rm b m (fun _ h => ((k _).mp h).1) (by
      intro d de
      have dm := d₀.space.down c.upper.tm de
      obtain ⟨j,je,o,w⟩ := plenty d₀ hi lbl gen c dm ⟨_,de,re.1.1.sub de,
        identity_below d₀.space dm (fun _ h => h)⟩
      exact ⟨_,(k _).mpr ⟨je,w⟩,o⟩)
  exact ⟨_,am,fun _ h => ((k _).mp (s h)).1,fun _ h => ⟨((k _).mp (s h)).2,l _ h⟩,r⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Words
end
