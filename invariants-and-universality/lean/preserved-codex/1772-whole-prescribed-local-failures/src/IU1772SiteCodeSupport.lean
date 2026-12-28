import IU1772ChannelSetSite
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
section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t u v w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W

def onInsert (ha : Slot ctx a) (hb : Slot ctx b) (p : α → ZFSet.{u} → Prop)
    (r : Test ctx.more (fun w => p w.2 w.1)) :
    Test ctx (fun w => p w (insert (a w) (b w))) :=
  assign (fun _ h => insert_mem W (ha.inside h) (hb.inside h))
    (adjoinTest W ha.up hb.up Slot.new) (p := p) r

def onLetters (ht : Slot ctx t) (p : α → ZFSet.{u} → Prop)
    (r : Test ctx.more (fun w => p w.2 w.1)) :
    Test ctx (fun w => p w (letters (t w))) := by
  refine assign (fun _ h => letters_mem W (ht.inside h)) ?_ (p := p) r
  exact onInsert W ht.up ht.up (fun w y => w.1 = prod y (t w.2))
    (cross W Slot.new ht.up.up Slot.new.up)

def onPart (hi : Slot ctx i) (hu : Slot ctx u) (hf : Slot ctx f)
    (p : α → ZFSet.{u} → Prop) (r : Test ctx.more (fun w => p w.2 w.1)) :
    Test ctx (fun w => p w (part (i w) (u w) (f w))) :=
  assign (fun _ h => inter_mem W (hf.inside h) (W.prod (hi.inside h) (hu.inside h)))
    (partTest W hi.up hu.up hf.up Slot.new) (p := p) r

def shortTest (hn : Slot ctx a) (hu : Slot ctx u) (hf : Slot ctx f) :
    Test ctx (fun w => f w = Short M (a w) (u w)) := by
  apply ((Test.mem Slot.new hf.up).iff
    ((subTest W Slot.new hu.up).and (belowTest W hn.up Slot.new))).all.iff_of
  intro w m
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    rw [short_iff]
    exact ⟨fun k => by
        have g := W.down (hf.inside m) k
        obtain ⟨s,l⟩ := (h _ g).mp k
        exact ⟨s,g,l⟩,fun ⟨s,g,l⟩ => (h _ g).mpr ⟨s,l⟩⟩
  intro eq x xm
  exact (congrArg (fun y => x ∈ y) eq).to_iff.trans
    (short_iff.trans (and_congr Iff.rfl (and_iff_right xm)))

def onShort (hn : Slot ctx a) (hu : Slot ctx u)
    (p : α → ZFSet.{u} → Prop) (r : Test ctx.more (fun w => p w.2 w.1)) :
    Test ctx (fun w => p w (Short M (a w) (u w))) :=
  assign (fun _ h => short_mem W (hn.inside h) (hu.inside h))
    (shortTest W hn.up hu.up Slot.new) (p := p) r

end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
