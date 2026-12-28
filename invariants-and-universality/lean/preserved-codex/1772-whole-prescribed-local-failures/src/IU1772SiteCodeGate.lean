import IU1772SiteCodeSupport
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def RulesAt (M C O U F H t l i a f : ZFSet.{u}) :=
  let p := pair a (part i l f)
  ∀ x ∈ l, pair i x ∈ f → One M C O U t p x ∧
    ∀ y ∈ l, pair i y ∈ f → Two M C O F H t p x y

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t u v w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W

def rulesTest (hc : Slot ctx c) (ho : Slot ctx o) (hu : Slot ctx u) (hf : Slot ctx f)
    (hh : Slot ctx h) (ht : Slot ctx t) (hl : Slot ctx l) (hi : Slot ctx i)
    (ha : Slot ctx a) (hs : Slot ctx s) :
    Test ctx (fun w => RulesAt M (c w) (o w) (u w) (f w) (h w) (t w) (l w) (i w) (a w) (s w)) := by
  apply ((partTest W hi.up.up hl.up.up hs.up.up Slot.new.up).and
    ((Test.pairIs W ha.up.up Slot.new.up Slot.new).and
      (legalTest W hc.up.up ho.up.up hu.up.up hf.up.up hh.up.up ht.up.up
        hi.up.up hl.up.up Slot.new hs.up.up))).ex.ex.iff_of
  intro w m
  constructor
  · rintro ⟨x,_,y,_,eq,eq',q⟩
    dsimp only at eq eq' q
    subst x y
    exact q
  · intro y
    have pm := inter_mem W (hs.inside m) (W.prod (hi.inside m) (hl.inside m))
    exact ⟨_,pm,_,W.pairing (ha.inside m) pm,rfl,rfl,y⟩

def gates (hd : Slot ctx d) (hc : Slot ctx c) (ho : Slot ctx o)
    (hu : Slot ctx u) (hf : Slot ctx f) (hh : Slot ctx h) (ht : Slot ctx t)
    (hi : Slot ctx i) (hy : Slot ctx y) :
    Test ctx (fun w => y w = gate M (d w) (c w) (o w) (u w) (f w) (h w) (t w) (i w)) := by
  refine equalityTest W hd hy (fun w => Prefix.inspect M (c w) (o w) (u w) (f w) (h w) (t w) (i w)) ?_
  refine splitTest W Slot.new (fun w a b => RulesAt M (c w.2) (o w.2) (u w.2) (f w.2)
    (h w.2) (t w.2) (letters (t w.2)) (i w.2) a b) ?_
  exact onLetters W ht.up.up.up (fun w l => RulesAt M (c w.2.2.2) (o w.2.2.2) (u w.2.2.2)
    (f w.2.2.2) (h w.2.2.2) (t w.2.2.2) l (i w.2.2.2) w.2.1 w.1)
    (rulesTest W hc.up.up.up.up ho.up.up.up.up hu.up.up.up.up hf.up.up.up.up hh.up.up.up.up
      ht.up.up.up.up Slot.new hi.up.up.up.up Slot.new.up.up Slot.new.up)
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
