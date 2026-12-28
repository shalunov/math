import IU1772StackProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Field (p : ZFSet.{u}) (φ : ZFSet.{u} → ZFSet.{u} → Prop) :=
  ∃ a b, p = pair a b ∧ φ a b

theorem field_pair {φ : ZFSet.{u} → ZFSet.{u} → Prop} :
    Field (pair a b) φ ↔ φ a b := by
  constructor
  · rintro ⟨x,y,e,v⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact v
  exact fun v => ⟨_,_,rfl,v⟩

theorem field_mem (tr : Transitive U) (k : pair a b ∈ U) : a ∈ U ∧ b ∈ U := by
  have l : ({a,b} : ZFSet.{u}) ∈ U := tr _ k (mem_pair.mpr (.inr rfl))
  exact ⟨tr _ l (mem_pair.mpr (.inl rfl)),tr _ l (mem_pair.mpr (.inr rfl))⟩

section
variable {α : Type (u+1)} {ctx : Env U α}
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : α → ZFSet.{u}} (tr : Transitive U)
include tr
def someAt (a : Slot ctx v₁) {p} (b : Test ctx.more p) :
    Test ctx (fun w => ∃ t ∈ v₁ w, p (t,w)) :=
  ((Test.mem Slot.new a.up).and b).ex.iff_of (fun _ m =>
    ⟨fun ⟨t,_,k,h⟩ => ⟨t,k,h⟩,fun ⟨t,k,h⟩ => ⟨t,tr _ (a.inside m) k,k,h⟩⟩)

def allAt (a : Slot ctx v₁) {p} (b : Test ctx.more p) :
    Test ctx (fun w => ∀ t ∈ v₁ w, p (t,w)) :=
  ((Test.mem Slot.new a.up).imp b).all.iff_of (fun _ m =>
    ⟨fun h t k => h t (tr _ (a.inside m) k) k,fun h t _ k => h t k⟩)

def unordered (x : Slot ctx v₁) (y : Slot ctx v₂) (z : Slot ctx v₃) :
    Test ctx (fun w => v₃ w = ({v₁ w,v₂ w} : ZFSet.{u})) := by
  apply ((Test.mem x z).and ((Test.mem y z).and
    (allAt tr z ((Test.eq Slot.new x.up).or (Test.eq Slot.new y.up))))).iff_of
  intro w _
  constructor
  · rintro ⟨a,b,h⟩
    exact ZFSet.ext (fun t => ⟨fun k => mem_pair.mpr (h t k),
      fun k => (mem_pair.mp k).elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)⟩)
  · intro k
    rw [k]
    exact ⟨mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),fun _ => mem_pair.mp⟩

def ordered (x : Slot ctx v₁) (y : Slot ctx v₂) (z : Slot ctx v₃) :
    Test ctx (fun w => v₃ w = pair (v₁ w) (v₂ w)) := by
  apply (Test.ex (Test.ex ((unordered tr x.up.up x.up.up Slot.new.up).and
    ((unordered tr x.up.up y.up.up Slot.new).and
      (unordered tr Slot.new.up Slot.new z.up.up))))).iff_of
  intro w m
  constructor
  · rintro ⟨a,_,b,_,ha,hb,h⟩
    dsimp only at ha hb h
    rw [h,ha,hb,pair_eq_singleton]
    rfl
  intro e
  have k : ({{v₁ w,v₁ w},{v₁ w,v₂ w}} : ZFSet.{u}) ∈ U := by
    rw [pair_eq_singleton]
    exact (show pair (v₁ w) (v₂ w) ∈ U from e ▸ z.inside m)
  exact ⟨_,tr _ k (mem_pair.mpr (.inl rfl)),_,tr _ k (mem_pair.mpr (.inr rfl)),
    rfl,rfl,by dsimp only; rw [pair_eq_singleton]; exact e⟩

def linked (x : Slot ctx v₁) (y : Slot ctx v₂) (z : Slot ctx v₃) :
    Test ctx (fun w => pair (v₁ w) (v₂ w) ∈ v₃ w) :=
  (someAt tr z (ordered tr x.up y.up Slot.new)).iff_of (fun _ _ =>
    ⟨fun ⟨_,k,e⟩ => e ▸ k,fun k => ⟨_,k,rfl⟩⟩)

def fieldTest (a : Slot ctx v₁) (φ : α → ZFSet.{u} → ZFSet.{u} → Prop)
    (b : Test ctx.more.more (fun z => φ z.2.2 z.2.1 z.1)) :
    Test ctx (fun w => Field (v₁ w) (φ w)) := by
  apply ((ordered tr Slot.new.up Slot.new a.up.up).and b).ex.ex.iff_of
  intro w m
  constructor
  · exact fun ⟨x,_,y,_,k,u⟩ => ⟨x,y,k,u⟩
  rintro ⟨x,y,k,u⟩
  obtain ⟨l,r⟩ := field_mem tr (k ▸ a.inside m : pair x y ∈ U)
  exact ⟨_,l,_,r,k,u⟩
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
