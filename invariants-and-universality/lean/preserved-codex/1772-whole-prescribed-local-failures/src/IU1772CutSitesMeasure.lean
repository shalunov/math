import IU1772CutSitesBounded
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
def Under (a c : ZFSet.{u}) :=
  Field a fun base f =>
    (Field base fun _ g => Field g fun v _ => Sub v c) ∧
      ∀ u ∈ f, Field u fun _ b => Field b fun _ z => z ∈ c

def Live (F a : ZFSet.{u}) :=
  Field a fun base _ => Field base fun p _ => p ∈ F

def Verdict (C O R x y a : ZFSet.{u}) :=
  Hit C O R (pair x y) a ∨ Neg C O R (pair x y) a

section
variable {α : Type (u+1)} {ctx : Env U α}
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : α → ZFSet.{u}} (tr : Transitive U)
include tr
def underTest (a : Slot ctx v₁) (c : Slot ctx v₂) :
    Test ctx (fun w => Under (v₁ w) (v₂ w)) :=
  fieldTest tr a (fun w b f =>
    (Field b fun _ g => Field g fun v _ => Sub v (v₂ w)) ∧
      ∀ u ∈ f, Field u fun _ p => Field p fun _ z => z ∈ v₂ w)
    ((fieldTest tr Slot.new.up
       (fun (w : ZFSet.{u} × ZFSet.{u} × α) _ g => Field g fun v _ => Sub v (v₂ w.2.2))
       (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) v _ => Sub v (v₂ w.2.2.2.2))
         (allAt tr Slot.new.up (Test.mem Slot.new c.up.up.up.up.up.up.up)))).and
      (allAt tr Slot.new (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) _ p => Field p fun _ z => z ∈ v₂ w.2.2.2)
        (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) _ z => z ∈ v₂ w.2.2.2.2.2)
          (Test.mem Slot.new c.up.up.up.up.up.up.up)))))

def liveTest (f : Slot ctx v₁) (a : Slot ctx v₂) :
    Test ctx (fun w => Live (v₁ w) (v₂ w)) :=
  fieldTest tr a (fun w b _ => Field b fun p _ => p ∈ v₁ w)
    (fieldTest tr Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × α) p _ => p ∈ v₁ w.2.2)
      (Test.mem Slot.new.up f.up.up.up.up))

def eventTest (x : Slot ctx v₁) (y : Slot ctx v₂) (p : Slot ctx v₃) (r : Slot ctx v₄) :
    Test ctx (fun w => pair (pair (v₁ w) (v₂ w)) (v₃ w) ∈ v₄ w) := by
  apply (Test.ex ((ordered tr x.up y.up Slot.new).and
    (linked tr Slot.new p.up r.up))).iff_of
  intro w m
  constructor
  · rintro ⟨z,_,e,h⟩
    dsimp only at e h
    rwa [e] at h
  intro k
  exact ⟨_,(field_mem tr (tr _ (r.inside m) k)).1,rfl,k⟩

def hitTest (c : Slot ctx v₁) (o : Slot ctx v₂) (r : Slot ctx v₃) (x : Slot ctx v₄)
    (y : Slot ctx v₅) (a : Slot ctx v₆) :
    Test ctx (fun w => Hit (v₁ w) (v₂ w) (v₃ w) (pair (v₄ w) (v₅ w)) (v₆ w)) :=
  someAt tr c ((linked tr a.up Slot.new o.up).and (eventTest tr x.up y.up Slot.new r.up))

def verdictTest (c : Slot ctx v₁) (o : Slot ctx v₂) (r : Slot ctx v₃) (x : Slot ctx v₄)
    (y : Slot ctx v₅) (a : Slot ctx v₆) :
    Test ctx (fun w => Verdict (v₁ w) (v₂ w) (v₃ w) (v₄ w) (v₅ w) (v₆ w)) :=
  (hitTest tr c o r x y a).or (allAt tr c ((linked tr Slot.new a.up o.up).imp
    (hitTest tr c.up o.up r.up x.up y.up Slot.new).not))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
