import IU1772BranchesRaw
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {α : Type (u+1)} {ctx : Env M α}
variable {c d p x y t f g k : α → ZFSet.{u}} {v : α → Nat → ZFSet.{u}}
variable {W : Space M}

inductive Arg (W : Space M) (ctx : Env M α) : (α → ZFSet.{u}) → Type (u+1)
  | direct {x : α → ZFSet.{u}} (s : Slot ctx x) : Arg W ctx x
  | old {c x : α → ZFSet.{u}} (hc : Slot ctx c) (hx : Slot ctx x) : Arg W ctx (fun w => check W (c w) (x w))
  | gen {c : α → ZFSet.{u}} (hc : Slot ctx c) : Arg W ctx (fun w => genName W (c w))

def Arg.up (a : Arg W ctx x) : Arg W ctx.more (fun w => x w.2) := by
  cases a with
  | direct l => exact .direct l.up
  | old h l => exact .old h.up l.up
  | gen h => exact .gen h.up

theorem Arg.inside (a : Arg W ctx x) (B : GroundZF M) {w} (h : ctx.fit w) : x w ∈ M := by
  cases a with
  | direct l => exact l.inside h
  | old r l => exact check_mem W B (r.inside h) (l.inside h)
  | gen l => exact gen_mem W B (l.inside h)

def Arg.read (a : Arg W ctx x) (B : GroundZF M) (b : Slot ctx y) :
    Test ctx (fun w => y w = x w) := by
  cases a with
  | direct l => exact Test.eq b l
  | old r l =>
    apply (checkedTest W r l b).iff_of
    intro w h
    dsimp only
    rw [check,dite_eq_left (r.inside h)]
    exact checked (total W (r.inside h)) B (l.inside h)
  | gen l =>
    apply (filterTest W l b).iff_of
    intro w h
    dsimp only
    rw [genName,dite_eq_left (l.inside h)]
    exact filter (total W (l.inside h)) B (b.inside h)

def Arg.bind (a : Arg W ctx x) (B : GroundZF M) {r : α → ZFSet.{u} → Prop}
    (q : Test ctx.more (fun w => r w.2 w.1)) :
    Test ctx (fun w => r w (x w)) :=
  ((a.up.read B Slot.new).and q).ex.iff_of fun _ h =>
    ⟨fun ⟨_,_,e,k⟩ => e ▸ k,fun k => ⟨_,a.inside B h,rfl,k⟩⟩

def Bundle (W : Space M) (ctx : Env M α) (v : α → Nat → ZFSet.{u}) :=
  ∀ i, Arg W ctx (fun w => v w i)

def Bundle.up (a : Bundle W ctx v) : Bundle W ctx.more (fun w => v w.2) :=
  fun i => (a i).up

def Bundle.more (a : Bundle W ctx v) (k : Arg W ctx x) :
    Bundle W ctx (fun w => push (x w) (v w)) := by
  intro i
  cases i with
  | zero => exact k
  | succ i => exact a i
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end
