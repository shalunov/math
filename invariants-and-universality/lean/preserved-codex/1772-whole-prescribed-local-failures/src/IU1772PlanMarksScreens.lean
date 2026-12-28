import IU1772PlanMarksAllocation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Uses (f j : ZFSet.{u}) := ∃ b, pair j b ∈ f

def Safeguard (C t a f : ZFSet.{u}) :=
  ∀ j x z, pair j (image x z) ∈ f → x ∈ t → ∀ y ∈ z, Grant C j x y → y ∈ a

def Separate (C t a f : ZFSet.{u}) :=
  ∀ j k, Uses f j → Uses f k → j ≠ k → ∀ z ∈ t,
    ∀ x ∈ t, ∀ y ∈ t, Grant C j x z → Grant C k y z → z ∈ a

def Screens (M C n t I : ZFSet.{u}) :=
  ∀ f ∈ Short M n (entries I t), Carries C f →
    ∃ a ∈ M, SmallIn M n a ∧ a ⊆ t ∧ Safeguard C t a f ∧ Separate C t a f

theorem screens (W : Space M) (V : Space N) (sub : M ⊆ N) (ns : NoShort M N n)
    (h : Hyp M D L) (idx : Indexed M n) (reg : Regular M n) (it : Indexed M t)
    (ot : OrdinalSet t) (hn : Indexed N n) (cm : C ∈ N) (tm : T ∈ N)
    (lock : LockedIntersections M n t e T) (s : I ⊆ e) (a : Allocation M N C n t I T) :
    Screens M C n t I := by
  intro f k u
  obtain ⟨r,fm,sm⟩ := short_iff.mp k
  obtain ⟨m,b⟩ := prior_small W V sub ns h idx reg it ot hn cm a fm sm r u
  have se : f ⊆ entries e t := by
    intro v l
    obtain ⟨j,w,g,k,rfl⟩ := mem_prod.mp (r l)
    exact pair_mem_prod.mpr ⟨s w,k⟩
  obtain ⟨p,q⟩ := overlap_small W V sub ns h idx reg it hn tm lock fm sm se
  refine ⟨_,W.union m p,small_union W idx.1 reg m p b q,?_,?_,?_⟩
  · intro z l
    rcases mem_union.mp l with v|v <;> exact (collect_iff.mp v).1
  · intro j x z l xt y yz grant
    have zt := (pair_mem_prod.mp (pair_mem_prod.mp (r l)).2).2
    have yt := ot.1 _ zt _ yz
    exact mem_union.mpr (.inl (collect_iff.mpr ⟨yt,_,l,rel_pair.mpr
      ⟨l,yt,prior_iff.mpr ⟨xt,yz,grant⟩⟩⟩))
  rintro j k ⟨b,l⟩ ⟨c,m⟩ ne z zt x xt y yt h g
  obtain ⟨_,_,_,_,v⟩ := a j (pair_mem_prod.mp (r l)).1
  obtain ⟨_,_,_,_,w⟩ := a k (pair_mem_prod.mp (r m)).1
  have y₀ := (v _ xt _ zt h).2
  have z₀ := (w _ yt _ zt g).2
  have e := pair_mem_prod.mpr ⟨l,m⟩
  exact mem_union.mpr (.inr (collect_iff.mpr ⟨zt,_,e,rel_pair.mpr
    ⟨e,zt,over_pair.mpr ⟨ne,y₀,z₀⟩⟩⟩))
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
