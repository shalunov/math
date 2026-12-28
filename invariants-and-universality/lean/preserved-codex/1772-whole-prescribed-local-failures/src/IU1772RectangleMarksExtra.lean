import IU1772PlanMarksProduct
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
def Has (f t j : ZFSet.{u}) := ∃ b ∈ letters t, pair j b ∈ f
def Extra (t I f a : ZFSet.{u}) :=
  pairSep (fun j b => Has f t j ∧ ∃ z ∈ a, b = outside t z ∧
    ¬∃ x ∈ t, pair j (image x z) ∈ f) I (letters t)

theorem extra_mem (W : Space M) (ht : t ∈ M) (im : I ∈ M) (fm : f ∈ M) (am : a ∈ M) :
    Extra t I f a ∈ M := by
  have l := letters_mem W ht
  have v := ((two ht l).cons fm).cons am
  exact relation W im l v _
    ((Test.someIn W (parameter v 3).up.up
      (Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up)).and
      (Test.someIn W (parameter v 0).up.up
        ((Test.pairIs W (parameter v 2).up.up.up Slot.new Slot.new.up).and
          (Test.someIn W (parameter v 2).up.up.up
            (markTest W Slot.new.up.up.up Slot.new Slot.new.up (parameter v 1).up.up.up.up)).not)))

theorem original (l : x ∈ t) (k : pair j (image x z) ∈ f ∪ Extra t I f a) :
    pair j (image x z) ∈ f := by
  rcases mem_union.mp k with u|u
  · exact u
  obtain ⟨_,_,_,_,_,v,_⟩ := rel_pair.mp u
  exact (disjoint l v).elim

theorem uses_iff : PlanMarks.Uses (f ∪ Extra t I f a) j ↔ PlanMarks.Uses f j := by
  constructor
  · rintro ⟨b,h⟩
    rcases mem_union.mp h with k|k
    · exact ⟨_,k⟩
    obtain ⟨_,_,⟨x,_,v⟩,_⟩ := rel_pair.mp k
    exact ⟨_,v⟩
  exact fun ⟨b,h⟩ => ⟨_,mem_union.mpr (.inl h)⟩

theorem touches_extra (h : touch f t ⊆ a) : touch (f ∪ Extra t I f a) t ⊆ a := by
  intro z l
  obtain ⟨zt,c,k,u⟩ := mem_sep.mp l
  rcases mem_union.mp k with v|v
  · exact h (mem_sep.mpr ⟨zt,_,v,u⟩)
  obtain ⟨j,_,b,_,rfl,_,x,m,rfl,_⟩ := mem_pairSep.mp v
  have eq := field_pair.mp (field_pair.mp u)
  exact eq.symm ▸ m
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
