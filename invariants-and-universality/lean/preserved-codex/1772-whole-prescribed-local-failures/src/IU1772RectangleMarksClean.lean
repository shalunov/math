import IU1772RectangleMarksInherit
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
theorem used_mem (W : Space N) (fN : f ∈ N) (l : PlanMarks.Uses f j) : j ∈ N := by
  obtain ⟨_,k⟩ := l
  exact (field_mem (fun _ h _ v => W.down h v) (W.down fN k)).1

section
variable {α : Type (u+1)} {ctx : Env N α} {c o r' l m d s : α → ZFSet.{u}} (W : Space N)
include W

def usedTest (hf : Slot ctx m) (hj : Slot ctx d) :
    Test ctx (fun w => PlanMarks.Uses (m w) (d w)) := by
  apply (Test.edge W hj.up Slot.new hf.up).ex.iff_of
  intro w h
  refine ⟨fun ⟨b,_,k⟩ => ⟨b,k⟩,?_⟩
  rintro ⟨b,k⟩
  exact ⟨b,(field_mem (fun _ h _ k => W.down h k) (W.down (hf.inside h) k)).2,k⟩

def rectangleTest (ht : Slot ctx l) (ha : Slot ctx s) (hf : Slot ctx m) :
    Test ctx (fun w => Rectangle (l w) (s w) (m w)) := by
  apply ((usedTest W hf.up Slot.new).imp
    (Test.every W ha.up
      ((Test.someIn W ht.up.up (markTest W Slot.new.up.up Slot.new Slot.new.up hf.up.up.up)).or
       (markTest W Slot.new.up ht.up.up Slot.new hf.up.up)))).all.iff_of
  intro w h
  exact ⟨fun p j k => p j (used_mem W (hf.inside h) k) k,fun p j _ => p j⟩

def safeguardTest (hc : Slot ctx c) (ht : Slot ctx l) (ha : Slot ctx s) (hf : Slot ctx m) :
    Test ctx (fun w => Safeguard (c w) (l w) (s w) (m w)) := by
  apply (Test.every W hf ((priorTest W hc.up.up ht.up.up Slot.new.up Slot.new).imp
    (Test.mem Slot.new ha.up.up)).all).iff_of
  intro w h
  constructor
  · intro p j x z k hx y yz b
    have tr : Transitive N := fun _ h _ k => W.down h k
    have zm := (field_mem tr (field_mem tr (W.down (hf.inside h) k)).2).2
    exact p _ k y (W.down zm yz) (prior_iff.mpr ⟨hx,yz,b⟩)
  rintro p u k y _ ⟨j,b,rfl,x,z,rfl,v,r,l⟩
  exact p j x z k v y r l

def separateTest (hc : Slot ctx c) (ht : Slot ctx l) (ha : Slot ctx s) (hf : Slot ctx m) :
    Test ctx (fun w => Separate (c w) (l w) (s w) (m w)) := by
  apply ((usedTest W hf.up.up Slot.new.up).imp ((usedTest W hf.up.up Slot.new).imp
    ((Test.eq Slot.new.up Slot.new).not.imp (Test.every W ht.up.up
      (Test.every W ht.up.up.up (Test.every W ht.up.up.up.up
        ((grantTest W hc.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up Slot.new.up.up).imp
          ((grantTest W hc.up.up.up.up.up Slot.new.up.up.up Slot.new Slot.new.up.up).imp
            (Test.mem Slot.new.up.up ha.up.up.up.up.up))))))))).all.all.iff_of
  intro w h
  exact ⟨fun p j k u v => p j (used_mem W (hf.inside h) u) k (used_mem W (hf.inside h) v) u v,
    fun p j _ k _ => p j k⟩

def cleanTest (hc : Slot ctx c) (ht : Slot ctx l) (ha : Slot ctx s) (hf : Slot ctx m) :
    Test ctx (fun w => Clean (c w) (l w) (s w) (m w)) := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  exact ((Test.every W ht ((Test.someIn W hf.up (endTest tr Slot.new Slot.new.up)).imp
    (Test.mem Slot.new ha.up))).iff_of (g := fun w => touch (m w) (l w) ⊆ s w) (fun _ _ =>
      ⟨fun p z k => p z (mem_sep.mp k).1 (mem_sep.mp k).2,
       fun p _ k x => p (mem_sep.mpr ⟨k,x⟩)⟩)).and
    ((rectangleTest W ht ha hf).and ((safeguardTest W hc ht ha hf).and
      (separateTest W hc ht ha hf)))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
