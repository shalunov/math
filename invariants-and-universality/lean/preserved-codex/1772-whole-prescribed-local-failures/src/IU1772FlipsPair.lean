import IU1772FlipsReverse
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

def Eligible (n F j : ZFSet.{u}) :=
  ∃ r ∈ F, Field r fun _ f => ∀ z ∈ n, pair j z ∈ f

def eligibleTest {α : Type (u+1)} {ctx : Env N α} {d l m : α → ZFSet.{u}}
    (W : Space N) (hn : Slot ctx d) (hf : Slot ctx l) (hj : Slot ctx m) :
    Test ctx (fun v => Eligible (d v) (l v) (m v)) := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  exact Test.someIn W hf (fieldTest tr Slot.new
    (fun (v : ZFSet.{u} × α) _ f => ∀ z ∈ d v.2, pair (m v.2) z ∈ f)
    (Test.every W hn.up.up.up (Test.edge W hj.up.up.up.up Slot.new Slot.new.up)))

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
theorem eligible_above (j₀ : Eligible n F₀ j) (zn : z ∈ n)
    {s : (U₀).Conditions} (hs : s ∈ G₀) :
    ∃ r ∈ G₀, (U₀).le r s ∧ ∀ a f, r.val = pair a f → pair j z ∈ f := by
  obtain ⟨w,m,a,f,eq,d⟩ := j₀
  obtain ⟨p,rfl⟩ := mem_range.mp m
  obtain ⟨r,g,l,k⟩ := (gu₀).directed hs p.property
  refine ⟨r,g,l,?_⟩
  intro u v er
  have h : pair u v ∈ (U₀).carrier := er ▸ r.property
  have t : pair a f ∈ (U₀).carrier := eq ▸ p.val.property
  apply ((top_order d₀ lbl h t).mp ?_).2.1 (d _ zn)
  unfold InternalForcing.le at k
  rw [er,eq] at k
  exact k

theorem paired_top (j₀ : Eligible n F₀ j) (k₀ : Eligible n F₀ k) (zn : z ∈ n)
    (p : (Q₀).Conditions) (ep : p.val = pack a f b g) :
    ∃ a' f', (∃ r ∈ G₀, r.val = pair a' f') ∧ Lock a' f' a f ∧
      pair j z ∈ f' ∧ pair k z ∈ f' := by
  obtain ⟨s,hs,_,es⟩ := (over_iff (P := P₀) (Q := U₀) (G := G₀)).mp p.property |>.2
  have st := (pair_inj.mp (es.symm.trans ep)).1
  obtain ⟨r,hr,l,m⟩ := eligible_above d₀ hi lbl gen j₀ zn hs
  obtain ⟨r',hr',l',m'⟩ := eligible_above d₀ hi lbl gen k₀ zn hr
  obtain ⟨a₁,_,f₁,_,eq,_⟩ := mem_pairSep.mp r.property
  obtain ⟨a₂,_,f₂,_,eq',_⟩ := mem_pairSep.mp r'.property
  have ta : pair a f ∈ (U₀).carrier := st ▸ s.property
  have t₁ : pair a₁ f₁ ∈ (U₀).carrier := eq ▸ r.property
  have t₂ : pair a₂ f₂ ∈ (U₀).carrier := eq' ▸ r'.property
  unfold InternalForcing.le at l l'
  rw [eq,st] at l
  rw [eq',eq] at l'
  have L' := (top_order d₀ lbl t₂ t₁).mp l'
  exact ⟨_,_,⟨_,hr',eq'⟩,Lock.trans L' ((top_order d₀ lbl t₁ ta).mp l),
    L'.2.1 (m _ _ eq),m' _ _ eq'⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
