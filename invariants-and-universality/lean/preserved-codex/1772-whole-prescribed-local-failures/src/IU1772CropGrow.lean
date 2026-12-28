import IU1772CropPoints
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
local notation "Q₀" => firstOrder W hn ht hy
theorem grow (reg : Regular M n) (h : pair a b ∈ (Q₀).carrier)
    (cm : c ∈ M) (ct : c ⊆ t) (sc : SmallIn M n c) :
    ∃ g, pair (a ∪ c) g ∈ (Q₀).carrier ∧
      pair (pair (a ∪ c) g) (pair a b) ∈ (Q₀).orderCode := by
  obtain ⟨at',am,sa,bm,g⟩ := (first_iff hy).mp h
  let d := a ∪ c
  have dm := W.union am cm
  have ad : a ⊆ d := fun _ m => mem_union.mpr (.inl m)
  have dt : d ⊆ t := fun _ m => (mem_union.mp m).elim (fun k => at' k) (fun k => ct k)
  let r := pairSep Eq d d
  have rm : r ∈ M := relation W dm dm (two am cm) _ (Test.eq Slot.new.up Slot.new)
  have ed (x) (hx : x ∈ d) (y) (hy : y ∈ d) : pair x y ∈ b ∪ r ↔ pair x y ∈ b ∨ x = y := by
    rw [mem_union,show pair x y ∈ r ↔ _ from rel_pair,and_iff_right hx,and_iff_right hy]
  have gg : Graph d (b ∪ r) := by
    refine ⟨?_,fun x k => (ed x k x k).mpr (.inr rfl),?_⟩
    · intro u l
      rcases mem_union.mp l with k|k
      · obtain ⟨x,m,y,n,rfl⟩ := mem_prod.mp (g.1 k)
        exact pair_mem_prod.mpr ⟨ad m,ad n⟩
      exact rel_sub k
    intro x m y l z
    apply (ed y l x m).mpr
    rcases (ed x m y l).mp z with k|k
    · obtain ⟨xh,yh⟩ := pair_mem_prod.mp (g.1 k)
      exact .inl (g.2.2 _ xh _ yh k)
    exact .inr k.symm
  have v : pair d (b ∪ r) ∈ (Q₀).carrier := (first_iff hy).mpr
    ⟨dt,dm,small_union W hn reg am cm sa sc,W.union bm rm,gg⟩
  refine ⟨_,v,rel_pair.mpr ⟨v,h,(cmp_iff dm (W.union bm rm) am bm).mpr ⟨ad,?_⟩⟩⟩
  intro x m y l
  rw [ed x (ad m) y (ad l)]
  exact ⟨fun k => k.elim id (fun e => e ▸ g.2.1 x m),Or.inl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
