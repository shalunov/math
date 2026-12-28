import IU1772FlipsFill
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families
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
include gen in
theorem plenty (c : Capacity M n t e) (rm : R ∈ M) (sm : SmallIn M e R) :
    ∃ j ∈ e, j ∉ R ∧ Eligible n F₀ j := by
  have W := d₀.space
  have nm := c.lower.idx.1
  have tm := c.lower.tm
  have em := c.upper.tm
  have re := c.upper.rt
  have tr : Transitive M := fun _ k _ w => W.down k w
  have v := (two em nm).cons rm
  let ok (p : ZFSet.{u}) := ∃ j ∈ e, j ∉ R ∧ Field p fun _ f => ∀ z ∈ n, pair j z ∈ f
  let S := ZFSet.sep ok (U₀).carrier
  have m : S ∈ M := sep_mem W (U₀).carrier_mem v _
    (Test.someIn W (parameter v 1)
      ((Test.mem Slot.new (parameter v 0).up).not.and
        (fieldTest tr input.up (fun (x : ZFSet.{u} × ZFSet.{u}) _ f =>
          ∀ z ∈ n, pair x.1 z ∈ f)
          (Test.every W (parameter v 2).up.up.up (Test.edge W Slot.new.up.up.up Slot.new Slot.new.up)))))
  have step (p : (U₀).Conditions) : ∃ q, (U₀).le q p ∧ q.val ∈ S := by
    obtain ⟨a,_,f,_,eq,u⟩ := mem_pairSep.mp p.property
    have cp : pair a f ∈ (U₀).carrier := eq ▸ p.property
    obtain ⟨am,fm,_⟩ := (top_iff d₀ lbl).mp cp
    obtain ⟨b,l,o,h⟩ := u.2.2.1
    have sa : SmallIn M e a := ⟨b,re.1.1.1 _ c.upper.nt _ l,o,h⟩
    obtain ⟨k,ke,_,sz⟩ := small_union W em re am rm sa sm
    have ex : ∃ j ∈ e, j ∉ a ∪ R := by
      by_contra! bad
      exact re.1.2 _ ke (restrict_below W em (W.union am rm) (W.down em ke)
        (fun _ l => bad _ l) sz)
    obtain ⟨j,je,out⟩ := ex
    have jm := singleton_mem W (W.down em je)
    have h' := tier_union W tm c.upper.reg am jm u
      (column_tier W (d₀.true_labels hi lbl).1 c je)
    have cq := (top_iff d₀ lbl).mpr ⟨W.union am jm,W.union fm (W.prod jm nm),h'⟩
    refine ⟨⟨_,cq⟩,?_,mem_sep.mpr ⟨cq,j,je,fun h => out (mem_union.mpr (.inr h)),
      _,_,rfl,fun _ h => mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h⟩))⟩⟩
    unfold InternalForcing.le
    rw [eq]
    exact (top_order d₀ lbl cq cp).mpr (column_lock (fun h => out (mem_union.mpr (.inl h))))
  obtain ⟨q,gq,k⟩ := (gu₀).meets m (fun _ h => (mem_sep.mp h).1) step
  obtain ⟨j,je,out,y⟩ := (mem_sep.mp k).2
  exact ⟨_,je,out,_,(mem_filterSet U₀ G₀ q).mpr gq,y⟩

theorem partner (c : Capacity M n t e) (p : (Q₀).Conditions) (je : j ∈ e) :
    ∃ k ∈ e, j ≠ k ∧ ¬ Active k p.val ∧ Eligible n F₀ k := by
  have W := d₀.space
  obtain ⟨_,_,_,_,b,bm,_,_,ep,_,u,_⟩ := rows d₀ hi lbl gen B p
  obtain ⟨s,sl,o,a⟩ := u.2.2.1
  have se := c.upper.rt.1.1.1 _ c.upper.nt _ (c.upper.reg.1.1.1 _ c.lower.nt _ sl)
  have sb : SmallIn M e b := ⟨_,se,o,a⟩
  have jm := W.down c.upper.tm je
  have sj := singleton_small W c.upper.tm c.upper.rt.1.1 c.upper.nt c.lower.nt jm
  obtain ⟨k,ke,l,w⟩ := plenty d₀ hi lbl gen c (W.union bm (singleton_mem W jm))
    (small_union W c.upper.tm c.upper.rt bm (singleton_mem W jm) sb sj)
  rw [ep]
  exact ⟨_,ke,fun h => l (mem_union.mpr (.inr (mem_singleton.mpr h.symm))),
    fun h => l (mem_union.mpr (.inl (active_pack.mp h))),w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
