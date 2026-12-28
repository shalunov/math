import IU1772SiteCodeOrder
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
def emptyTest (ha : Slot ctx a) : Test ctx (fun w => a w = ∅) := by
  apply (Test.EmptySet W ha).iff_of
  intro w _
  constructor
  · intro e
    exact ZFSet.ext fun x => ⟨fun h => (e ⟨x,h,rfl⟩).elim,fun h => (notMem_empty _ h).elim⟩
  rintro e ⟨x,h,_⟩
  exact notMem_empty x (e ▸ h)

def hostTest (ht : Slot ctx t) (hc : Slot ctx c) (hh : Slot ctx h) :
    Test ctx (fun v => h v = host M (t v) (c v)) :=
  onProd W ht ht (fun w X => h w = pairSep (HostBit M) X (c w))
    (relationTest W Slot.new hc.up hh.up (fun _ => HostBit M)
      (splitTest W (ctx := ctx.more.more.more) Slot.new
        (fun z _ g => split M g fun _ F => z.2.1 ∈ F)
        (splitTest W (ctx := ctx.more.more.more.more.more) Slot.new
          (fun z _ F => z.2.2.2.1 ∈ F) (Test.mem Slot.new.up.up.up.up.up Slot.new))))

def trimTest (hc : Slot ctx c) (hn : Slot ctx a) (ht : Slot ctx t) (he : Slot ctx e)
    (hr : Slot ctx r) :
    Test ctx (fun v => r v = trimTable M (c v) (a v) (t v) (e v)) :=
  onProd W he ht (fun w X => r w = pairSep
    (fun y p => split M y fun j z => Traced M (a w) j z p) X (c w))
    (relationTest W Slot.new hc.up hr.up
      (fun w y p => split M y fun j z => Traced M (a w.2) j z p)
      (splitTest W (ctx := ctx.more.more.more) Slot.new.up (fun w j z => Traced M (a w.2.2.2) j z w.1)
        (Signed.traceTest W hn.up.up.up.up.up Slot.new.up Slot.new Slot.new.up.up)))

def requestTest (ht : Slot ctx t) (hc : Slot ctx c) (hr : Slot ctx r) :
    Test ctx (fun v => r v = request M (t v) (c v) ∅) := by
  have eq (w) : zeroMatrix (t w) (c w) ∅ = ∅ :=
    ZFSet.ext fun _ => ⟨fun h => by
      obtain ⟨_,_,_,_,_,e⟩ := mem_pairSep.mp h
      exact (notMem_empty _ e).elim,fun l => (notMem_empty _ l).elim⟩
  have p : Test ctx (fun w => r w = guest M (t w) (c w) ∅) := by
    refine assign (a := fun _ => (∅ : ZFSet.{u})) (fun _ k => empty_mem W (ht.inside k))
      (emptyTest W Slot.new) (p := fun w k => r w = guest M (t w) (c w) k) ?_
    exact onProd W ht.up ht.up (fun w X => r w.2 = pairSep
      (fun v p => split M v fun x y => RawBit w.1 x y p) X (c w.2))
      (requestedTest W Slot.new hc.up.up Slot.new.up hr.up.up)
  apply p.iff_of
  intro w _
  rw [request,eq]
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
