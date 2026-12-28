import IU1772RectangleMarksClean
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
section
variable {α : Type (u+1)} {ctx : Env N α} {c o r' l m d s : α → ZFSet.{u}} (W : Space N)
include W
def keepsTest (hp : Slot ctx s) (hu : Slot ctx m) : Test ctx (fun w => Mark (s w) (m w)) :=
  fieldTest (fun _ h _ k => W.down h k) hp (fun w _ f => m w ∈ f) (Test.mem hu.up.up Slot.new)

def outsideTest (ht : Slot ctx l) (hu : Slot ctx m) :
    Test ctx (fun w => Field (m w) fun _ b => Field b fun x _ => x = l w) := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  exact fieldTest tr hu (fun w _ b => Field b fun x _ => x = l w)
    (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × α) x _ => x = l w.2.2)
      (Test.eq Slot.new.up ht.up.up.up.up))

def bannerTest (hc : Slot ctx c) (ho : Slot ctx o) (hr : Slot ctx r') (ht : Slot ctx l)
    (hp : Slot ctx s) : Test ctx (fun w => Banner (c w) (o w) (r' w) (l w) (s w)) := by
  apply (Test.someIn W hc ((Test.mem Slot.new hr.up).and ((Test.edge W hp.up Slot.new ho.up).and
    ((keepsTest W hp.up.up Slot.new).imp ((keepsTest W Slot.new.up Slot.new).or
      (outsideTest W ht.up.up Slot.new))).all))).iff_of
  intro w m
  constructor
  · rintro ⟨a,k,r,q,v⟩
    refine ⟨a,k,r,q,?_⟩
    intro u b
    obtain ⟨p,f,eq,h⟩ := b
    have pm : pair p f ∈ N := eq ▸ hp.inside m
    exact v u (W.down (field_mem (fun _ h _ k => W.down h k) pm).2 h) ⟨_,_,eq,h⟩
  exact fun ⟨a,k,r,q,v⟩ => ⟨a,k,r,q,fun u _ => v u⟩

def markedTest (hc : Slot ctx c) (ho : Slot ctx o) (hr : Slot ctx r') (ht : Slot ctx l)
    (hp : Slot ctx s) : Test ctx (fun w => Marked (c w) (o w) (r' w) (l w) (s w)) := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  apply ((bannerTest W hc ho hr ht hp).and
    (fieldTest tr hp (fun w a f => Field a fun _ b => Field b fun x _ => Clean (c w) (l w) x f)
      (fieldTest tr Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × α) _ b =>
        Field b fun x _ => Clean (c w.2.2) (l w.2.2) x w.1)
        (fieldTest tr Slot.new
          (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) x _ =>
            Clean (c w.2.2.2.2) (l w.2.2.2.2) x w.2.2.1)
          (cleanTest W hc.up.up.up.up.up.up ht.up.up.up.up.up.up Slot.new.up Slot.new.up.up.up.up))))).iff_of
  intro w _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,f,rfl',p,b,rfl,a,y,rfl,k⟩
    exact ⟨_,_,_,_,rfl',k⟩
  exact fun ⟨p,a,b,f,e,k⟩ => ⟨_,_,e,p,_,rfl,a,b,rfl,k⟩
end

theorem marked_mem (W : Space N) (cm : C ∈ N) (om : O ∈ N) (rm : R ∈ N) (tm : t ∈ N) :
    ZFSet.sep (Marked C O R t) C ∈ N := by
  have u := ((two rm tm).cons om).cons cm
  exact sep_mem W cm u _ (markedTest W (parameter u 0) (parameter u 1)
    (parameter u 2) (parameter u 3) input)
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
