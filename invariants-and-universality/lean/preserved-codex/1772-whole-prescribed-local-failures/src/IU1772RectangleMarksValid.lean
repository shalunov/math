import IU1772RectangleMarksSize
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem valid (W : Space M) (ht : t ∈ M) (h : Legal C O M U F H t j p f) :
    Legal C O M U F H t j p (f ∪ Extra t I f a) := by
  have sep {x y z} (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t)
      (l : pair j (image x y) ∈ f ∪ Extra t I f a)
      (k : pair j (outside t z) ∈ f ∪ Extra t I f a) : y ≠ z := by
    have m := original hx l
    rcases mem_union.mp k with u|u
    · exact (mixed_iff W ht hx hy hz).1.mp ((h _ (shapes.mpr (.inl ⟨_,hx,_,hy,rfl⟩)) m).2 _
        (shapes.mpr (.inr ⟨_,hz,rfl⟩)) u)
    obtain ⟨_,_,_,w,_,eq,n⟩ := rel_pair.mp u
    have e := (pair_inj.mp eq).2
    intro yz
    subst w z
    exact n ⟨_,hx,m⟩
  intro b hb l
  constructor
  · rcases shapes.mp hb with ⟨x,hx,z,hz,rfl⟩|⟨z,hz,rfl⟩
    · exact (h _ hb (original hx l)).1
    exact outside_ok ht (W.down ht hz)
  intro c hc m
  rcases shapes.mp hb with ⟨x,hx,z,hz,rfl⟩|⟨z,hz,rfl⟩ <;>
    rcases shapes.mp hc with ⟨y,hy,w,hw,rfl⟩|⟨w,hw,rfl⟩
  · exact (h _ hb (original hx l)).2 _ hc (original hy m)
  · exact (mixed_iff W ht hx hz hw).1.mpr (sep hx hz hw l m)
  · exact (mixed_iff W ht hy hw hz).2.mpr (sep hy hw hz m l)
  exact outside_pair ht (W.down ht hz) (W.down ht hw)

def Rectangle (t a f : ZFSet.{u}) :=
  ∀ j, PlanMarks.Uses f j → ∀ z ∈ a, (∃ x ∈ t, pair j (image x z) ∈ f) ∨ pair j (outside t z) ∈ f

theorem rectangular (s : f ⊆ entries I t) (v : a ⊆ t) :
    Rectangle t a (f ∪ Extra t I f a) := by
  intro j k z m
  obtain ⟨b,l⟩ := uses_iff.mp k
  obtain ⟨ji,bl⟩ := pair_mem_prod.mp (s l)
  by_cases h : ∃ x ∈ t, pair j (image x z) ∈ f
  · obtain ⟨x,xt,u⟩ := h
    exact .inl ⟨_,xt,mem_union.mpr (.inl u)⟩
  exact .inr (mem_union.mpr (.inr (rel_pair.mpr
    ⟨ji,shapes.mpr (.inr ⟨_,v m,rfl⟩),⟨b,bl,l⟩,z,m,rfl,h⟩)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
