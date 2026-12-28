import IU1772BoardsLayout
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {d' v' c' g' : ZFSet.{u}}
variable (l₀ : Layout M C n t I a b f v c g S H)
include l₀

theorem Layout.flip : Layout M C n t I v c g a b f S H :=
  ⟨l₀.right,l₀.left,reverse l₀.common,l₀.points,l₀.slots,l₀.second,l₀.first,l₀.include₂,l₀.include₁,
    fun _ _ _ x h => mem_union.mpr (mem_union.mp (l₀.origin _ _ _ x h)).symm,l₀.unique,l₀.marked⟩

theorem Layout.target (k : pair j (pair x z) ∈ H) : z ∈ S :=
  l₀.marked.1 (touches k (pair_mem_prod.mp
    (pair_mem_prod.mp ((short_iff.mp l₀.slots).1 k)).2).2)

theorem Layout.on_side (u : PlanMarks.Uses f j) (k : z ∈ a)
    (m : pair j (pair x z) ∈ H) : pair j (pair x z) ∈ f := by
  rcases l₀.left.2.2.2.2.2.2.2.1 j u _ k with ⟨y,_,w⟩|w
  · have eq := l₀.unique.1 _ _ _ _ (l₀.include₁ w) m
    exact eq ▸ w
  have eq := l₀.unique.1 _ _ _ _ (l₀.include₁ w) m
  rw [← eq]
  exact w

theorem Layout.both (xt : x ∈ t) (yt : y ∈ t)
    (u : pair j (image x d') ∈ H) (w : pair j (image y z) ∈ H) (l : d' ∈ a) (m : z ∈ a) :
    (pair j (image x d') ∈ f ∧ pair j (image y z) ∈ f) ∨
    (pair j (image x d') ∈ g ∧ pair j (image y z) ∈ g) := by
  by_cases k : PlanMarks.Uses f j
  · exact .inl ⟨l₀.on_side k l u,l₀.on_side k m w⟩
  exact .inr ⟨(mem_union.mp (l₀.origin _ _ _ xt u)).resolve_left (fun r => k ⟨_,r⟩),
    (mem_union.mp (l₀.origin _ _ _ yt w)).resolve_left (fun r => k ⟨_,r⟩)⟩

def Old (H d' g' : ZFSet.{u}) :=
  ∀ j x z, pair j (pair x z) ∈ H → z ∈ d' → pair j (pair x z) ∈ g'

theorem Layout.old (u : PlanMarks.Uses H j) (k : z ∈ S) (m : z ∈ d')
    (r : Rigid t g') (o : Old H d' g') (l : pair j (pair x z) ∈ g') : pair j (pair x z) ∈ H := by
  rcases l₀.marked.2.1 j u _ k with ⟨y,_,w⟩|w
  · have eq := r.1 _ _ _ _ (o _ _ _ w m) l
    exact eq ▸ w
  have eq := r.1 _ _ _ _ (o _ _ _ w m) l
  rw [← eq]
  exact w

theorem Layout.distinct (xt : x ∈ t) (p : pair j (image x d') ∈ H)
    (q : pair j (image y z) ∈ g') (zd : z ∈ d') (r : Rigid t g') (o : Old H d' g')
    (w : Carries C g') : x ≠ y := by
  intro eq
  subst y
  have zs := l₀.marked.2.2.1 _ _ _ p xt _ zd (w _ q)
  have k := l₀.old ⟨_,p⟩ zs zd r o q
  exact mem_irrefl _ ((l₀.unique.2 _ _ _ _ xt k p) ▸ zd)

theorem Layout.overlap (xt : x ∈ t) (yt : y ∈ t) (ut : u ∈ t) (wt : w ∈ t)
    (p : pair j (image x d') ∈ H) (q : pair j (image y z) ∈ g')
    (p' : pair k (image u d') ∈ H) (q' : pair k (image w z) ∈ g') (ne : j ≠ k)
    (zt : z ∈ t) (zd : z ∈ d') (r : Rigid t g') (o : Old H d' g') (l : Carries C g') :
    (d' ∈ a ∧ z ∈ a) ∨ (d' ∈ v ∧ z ∈ v) := by
  have ha := l _ q
  have hb := l _ q'
  have zs := l₀.marked.2.2.2 j k ⟨_,p⟩ ⟨_,p'⟩ ne z zt y yt w wt ha hb
  have lift := l₀.old ⟨_,p⟩ zs zd r o q
  have zside : z ∈ a ∨ z ∈ v := (mem_union.mp (l₀.origin _ _ _ yt lift)).imp
    (fun h => Boards.target l₀.left h) (fun h => Boards.target l₀.right h)
  rcases mem_union.mp (l₀.origin _ _ _ xt p) with h|h <;>
    rcases mem_union.mp (l₀.origin _ _ _ ut p') with m|m
  · exact .inl ⟨Boards.target l₀.left h,
      l₀.left.2.2.2.2.2.2.2.2.2 j k ⟨_,h⟩ ⟨_,m⟩ ne _ zt _ yt _ wt ha hb⟩
  · exact zside.imp (fun b => ⟨Boards.target l₀.left h,b⟩) (fun b => ⟨Boards.target l₀.right m,b⟩)
  · exact zside.imp (fun b => ⟨Boards.target l₀.left m,b⟩) (fun b => ⟨Boards.target l₀.right h,b⟩)
  exact .inr ⟨Boards.target l₀.right h,
    l₀.right.2.2.2.2.2.2.2.2.2 j k ⟨_,h⟩ ⟨_,m⟩ ne _ zt _ yt _ wt ha hb⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
end
