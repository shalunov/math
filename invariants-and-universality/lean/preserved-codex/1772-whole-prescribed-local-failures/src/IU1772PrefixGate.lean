import IU1772PrefixRelations
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def inspect (M C O U F H t i p : ZFSet.{u}) :=
  split M p fun a f => Legal C O M U F H t i (pair a (trim i t f)) f

def gate (M D C O U F H t i : ZFSet.{u}) :=
  ZFSet.sep (inspect M C O U F H t i) D

theorem gate_iff (ha : a ∈ M) (hf : f ∈ M) :
    pair a f ∈ gate M D C O U F H t i ↔ pair a f ∈ D ∧
      Legal C O M U F H t i (pair a (trim i t f)) f :=
  mem_sep.trans (and_congr_right fun _ =>
    split_iff.trans ((and_iff_right ha).trans (and_iff_right hf)))

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def checkTest (hc : Slot ctx c) (ho : Slot ctx o) (hu : Slot ctx g) (hf : Slot ctx h)
    (hh : Slot ctx k) (ht : Slot ctx (fun _ => t)) (hl : Slot ctx (fun _ => letters t))
    (hi : Slot ctx i) (ha : Slot ctx a) (hs : Slot ctx f) :
    Test ctx (fun v => Legal (c v) (o v) M (g v) (h v) (k v) t (i v)
      (pair (a v) (trim (i v) t (f v))) (f v)) := by
  apply ((partTest W hi.up.up hl.up.up hs.up.up Slot.new.up).and
    ((Test.pairIs W ha.up.up Slot.new.up Slot.new).and
      (legalTest W hc.up.up ho.up.up hu.up.up hf.up.up hh.up.up ht.up.up
        hi.up.up hl.up.up Slot.new hs.up.up))).ex.ex.iff_of
  intro v m
  constructor
  · rintro ⟨u,_,w,_,eq,eq',y⟩
    dsimp only at eq eq' y
    subst u w
    exact y
  · intro y
    have pm := inter_mem W (hs.inside m) (W.prod (hi.inside m) (hl.inside m))
    exact ⟨_,pm,_,W.pairing (ha.inside m) pm,rfl,rfl,y⟩

def inspectTest (hc : Slot ctx c) (ho : Slot ctx o) (hu : Slot ctx g) (hf : Slot ctx h)
    (hh : Slot ctx k) (ht : Slot ctx (fun _ => t)) (hl : Slot ctx (fun _ => letters t))
    (hi : Slot ctx i) (hp : Slot ctx p) :
    Test ctx (fun v => inspect M (c v) (o v) (g v) (h v) (k v) t (i v) (p v)) :=
  splitTest W hp (fun v a f => Legal (c v) (o v) M (g v) (h v) (k v) t (i v)
    (pair a (trim (i v) t f)) f)
    (checkTest W hc.up.up ho.up.up hu.up.up hf.up.up hh.up.up ht.up.up hl.up.up
      hi.up.up Slot.new.up Slot.new)

def gateTest (hd : Slot ctx d) (hc : Slot ctx c) (ho : Slot ctx o) (hu : Slot ctx g)
    (hf : Slot ctx h) (hh : Slot ctx k) (ht : Slot ctx (fun _ => t))
    (hl : Slot ctx (fun _ => letters t)) (hi : Slot ctx i) (hy : Slot ctx y) :
    Test ctx (fun v => y v = gate M (d v) (c v) (o v) (g v) (h v) (k v) t (i v)) :=
  equalityTest W hd hy (fun v => inspect M (c v) (o v) (g v) (h v) (k v) t (i v))
    (inspectTest W hc.up ho.up hu.up hf.up hh.up ht.up hl.up hi.up Slot.new)
end

theorem gate_mem (W : Space M) (dm : D ∈ M) (cm : C ∈ M) (om : O ∈ M)
    (um : U ∈ M) (fm : F ∈ M) (hm : H ∈ M) (tm : t ∈ M) (im : i ∈ M) :
    gate M D C O U F H t i ∈ M := by
  have v := ((((((two im tm).cons hm).cons fm).cons um).cons om).cons cm).cons (letters_mem W tm)
  exact sep_mem W dm v _ (inspectTest W (t := t) (parameter v 1) (parameter v 2)
    (parameter v 3) (parameter v 4) (parameter v 5) (parameter v 7) (parameter v 0)
    (parameter v 6) input)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
