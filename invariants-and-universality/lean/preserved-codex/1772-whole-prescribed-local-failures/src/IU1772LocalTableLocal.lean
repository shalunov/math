import IU1772LocalTableStopped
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

include B am ol lang in

theorem full_local (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) (ac : Indexing M)
    {J' : ZFSet.{u}} (sel : Selected D T S J') :
    let N := extension b₀.forcing G
    ∀ r ∈ N, Infinite N r → InfinitePart N D V J' r {∅} ∧
      ((∃ H ∈ N, Universal N r H) ↔ r ∉ J') := by
  intro N r rm ir
  obtain ⟨_,_,power,_,sites,_⟩ := full_preservation d₀ om o B am ol lang h b₀ sr f g z
  obtain ⟨s,m,nxt,at',away⟩ := power _ rm ir
  have neg (k : r ∈ J') : (¬ ∃ H ∈ N, Universal N r H) ∧ Minimum N .unrestricted r s := by
    obtain ⟨i,hi,si,p⟩ := (sel _).mp k
    obtain ⟨n,t,e,l⟩ := d₀.labels hi
    have q := single_value d₀.table.tau.2.1 l.2.2.2.2.1 p
    subst t
    have a := (sites _ hi _ _ _ l).2.1
    rw [next_same nxt a]
    exact stopped_graph d₀ om o B am ol lang hi l h b₀ sr f g z ac si
  have pos (k : r ∉ J') : (∃ H ∈ N, Universal N r H) ∧ Minimum N .unrestricted r {∅} := by
    by_cases q : RangeAt D T r
    · obtain ⟨i,hi,p⟩ := q
      obtain ⟨n,t,e,l⟩ := d₀.labels hi
      have eq := single_value d₀.table.tau.2.1 l.2.2.2.2.1 p
      subst t
      have out : i ∉ S := fun y => k ((sel _).mpr ⟨i,hi,y,p⟩)
      obtain ⟨H,hm,u,a⟩ := continued_graph d₀ om o B am ol lang hi l h b₀ sr f g z out
      exact ⟨⟨_,hm,u⟩,a⟩
    exact away_successors d₀ om o B am ol lang h b₀ sr f g z _ rm ir q
  exact ⟨⟨_,m,nxt,at',away,fun k => (neg k).2,fun k => (pos k).2⟩,
    fun y k => (neg k).1 y,fun k => (pos k).1⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.LocalTable
end
