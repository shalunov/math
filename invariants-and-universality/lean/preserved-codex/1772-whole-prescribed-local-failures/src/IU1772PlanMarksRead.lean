import IU1772PlanMarksEarlier
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def AtTrace (N t H F y l : ZFSet.{u}) :=
  ∃ a ∈ t, pair a l ∈ F ∧ ∃ b ∈ t, Step a b ∧ TraceAt N t H b y

section
variable {α : Type (u+1)} {ctx : Env N α} {t h f y l s : α → ZFSet.{u}}
def heightTest (W : Space N) (ht : Slot ctx t) (hh : Slot ctx h) (hs : Slot ctx s) (hy : Slot ctx y) :
    Test ctx (fun w => TraceAt N (t w) (h w) (s w) (y w)) :=
  ((Test.edge W hs.up Slot.new hh.up).and (Test.every W ht.up
    ((Test.mem Slot.new hy.up.up).iff (Test.mem Slot.new Slot.new.up)))).ex

def atTraceTest (W : Space N) (ht : Slot ctx t) (hh : Slot ctx h) (hf : Slot ctx f) (hy : Slot ctx y)
    (hl : Slot ctx l) : Test ctx (fun w => AtTrace N (t w) (h w) (f w) (y w) (l w)) :=
  Test.someIn W ht ((Test.edge W Slot.new hl.up hf.up).and (Test.someIn W ht.up
    ((Test.Step W Slot.new.up Slot.new).and
      (heightTest W ht.up.up hh.up.up Slot.new hy.up.up))))
end

theorem trace_unique (ot : OrdinalSet t) (func : IsFunc t U H)
    (zt : z ∈ t) (yt : y ∈ t) (r : AtTrace N t H (offsets M n t x) y l)
    (q : AtTrace N t H (offsets M n t x) z l) : y = z := by
  obtain ⟨a,at',al,b,bt,ab,u⟩ := r
  obtain ⟨c,ct,cl,d,dt,cd,v⟩ := q
  have w := (rel_pair.mp al).2.2
  have k := (rel_pair.mp cl).2.2
  have e : a = c := ZFSet.ext fun i => ⟨fun m => order_inclusion ot at' ct w k (fun _ p => p) m,
    fun m => order_inclusion ot ct at' k w (fun _ p => p) m⟩
  subst c
  have e' := (step_one ab).trans (step_one cd).symm
  subst d
  exact unique_height ot yt zt (fun _ _ h l => (func.2 _ bt).unique h l) u v
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
