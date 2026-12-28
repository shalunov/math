import IU1772SiteCodeRecursive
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
def rawTest (hc : Slot ctx c) (hn : Slot ctx a) (ht : Slot ctx t) (he : Slot ctx e)
    (hd : Slot ctx d) :
    Test ctx (fun w => d w = raw M (c w) (a w) (t w) (e w)) := by
  refine onLetters W ht (fun w l => d w = prod (c w) (Short M (a w) (prod (e w) l))) ?_
  refine onProd W he.up Slot.new (fun w x => d w.2 = prod (c w.2) (Short M (a w.2) x)) ?_
  exact onShort W hn.up.up Slot.new (fun w s => d w.2.2 = prod (c w.2.2) s)
    (cross W hc.up.up.up Slot.new hd.up.up.up)

def firstTest (hn : Slot ctx a) (ht : Slot ctx t) (hy : Slot ctx y) (hf : Slot ctx f) :
    Test ctx (fun w => f w = first M (a w) (t w) (y w)) :=
  onShort W hn ht (fun w u => f w = pairSep Graph u (y w))
    (relationTest W Slot.new hy.up hf.up (fun _ => Graph) (graphTest W Slot.new.up Slot.new))

def graphOrder (hf : Slot ctx f) (hq : Slot ctx q) :
    Test ctx (fun w => q w = pairSep (graphLe M) (f w) (f w)) :=
  relationTest W hf hf hq (fun _ => graphLe M) (cmpTest W Slot.new.up Slot.new (fun _ => Signed.Induced)
    (inducedTest W Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new))

def tandemTest (hc : Slot ctx c) (ho : Slot ctx o) (hq : Slot ctx q) (hr : Slot ctx r) :
    Test ctx (fun w => r w = pairSep (tandem M (o w) (q w)) (c w) (c w)) :=
  relationTest W hc hc hr (fun w => tandem M (o w) (q w))
    (cmpTest W Slot.new.up Slot.new
      (fun w a f b g => pair a b ∈ o w.2.2 ∧ pair f g ∈ q w.2.2)
      ((Test.edge W Slot.new.up.up.up Slot.new.up ho.up.up.up.up.up.up).and
        (Test.edge W Slot.new.up.up Slot.new hq.up.up.up.up.up.up)))

def atOrder (hc : Slot ctx c) (hr : Slot ctx r) (hi : Slot ctx i) (ho : Slot ctx o) :
    Test ctx (fun w => o w = pairSep (AtLe (r w) (i w)) (c w) (c w)) :=
  relationTest W hc hc ho (fun w => AtLe (r w) (i w))
    (atTest W hr.up.up hi.up.up Slot.new.up Slot.new)

def bookTest (hu : Slot ctx u) (ht : Slot ctx t) (hb : Slot ctx b) :
    Test ctx (fun w => b w = books M (u w) (t w)) := by
  have l := onProd W ht.up ht.up (fun w x => w.1 ⊆ prod x (u w.2) ∧
    ∀ a ∈ x, Cell (u w.2) w.1 a ∈ M ∧ Relative.Below M (Cell (u w.2) w.1 a) (t w.2))
    ((Test.every W Slot.new.up (Test.prod W Slot.new.up hu.up.up.up Slot.new)).and
      (Signed.boundTest W hu.up.up ht.up.up Slot.new.up Slot.new))
  apply ((Test.mem Slot.new hb.up).iff l).all.iff_of
  intro w m
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    rw [books_iff]
    exact ⟨fun k => by
        have g := W.down (hb.inside m) k
        obtain ⟨s,l⟩ := (h _ g).mp k
        exact ⟨s,g,l⟩,fun ⟨s,g,l⟩ => (h _ g).mpr ⟨s,l⟩⟩
  intro eq x xm
  exact (congrArg (fun y => x ∈ y) eq).to_iff.trans
    (books_iff.trans (and_congr Iff.rfl (and_iff_right xm)))

def scheduledTest (he : Slot ctx e) (hx : Slot ctx x) (hf : Slot ctx f) :
    Test ctx (fun w => Book.Scheduled (e w) (x w) (f w)) :=
  (Test.func W he hx hf).and (Test.every W hx (Test.every W he.up
    (Test.someIn W he.up.up ((Test.mem Slot.new.up Slot.new).and
      (Test.edge W Slot.new Slot.new.up.up hf.up.up.up)))))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
