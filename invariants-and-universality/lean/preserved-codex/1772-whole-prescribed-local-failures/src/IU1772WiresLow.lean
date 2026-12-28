import IU1772WiresPair
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Low (M D V t O B₀ Γ A j x y z p : ZFSet.{u}) :=
  ∃ C ∈ M, C = current M D V (letters t) j Γ ∧
    ∃ U ∈ M, U = pairSep (StepLe M O) C C ∧
      ∃ K ∈ M, pair j K ∈ B₀ ∧
        ∃ H ∈ M, H = guest M t C K ∧
          ∃ b ∈ C, Under b z ∧ Verdict C U H x y b ∧ pair p b ∈ A

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {d v o b g a j x y z p c l h : α → ZFSet.{u}}
variable (W : Space M)
include W

def findTest (hc : Slot ctx c) (hl : Slot ctx l) (hh : Slot ctx h) (ha : Slot ctx a)
    (hx : Slot ctx x) (hy : Slot ctx y) (hz : Slot ctx z) (hp : Slot ctx p) :
    Test ctx (fun w => ∃ r ∈ c w, Under r (z w) ∧ Verdict (c w) (l w) (h w) (x w) (y w) r ∧
      pair (p w) r ∈ a w) := by
  have tr : Transitive M := fun _ m _ k => W.down m k
  exact Test.someIn W hc ((underTest tr Slot.new hz.up).and
    ((verdictTest tr hc.up hl.up hh.up hx.up hy.up Slot.new).and (Test.edge W hp.up Slot.new ha.up)))

def lowTest (hd : Slot ctx d) (hv : Slot ctx v)
    (hl : Slot ctx (fun _ => letters t)) (ht : Slot ctx (fun _ => prod t t))
    (ho : Slot ctx o) (hb : Slot ctx b) (hg : Slot ctx g) (ha : Slot ctx a)
    (hj : Slot ctx j) (hx : Slot ctx x) (hy : Slot ctx y) (hz : Slot ctx z) (hp : Slot ctx p) :
    Test ctx (fun w => Low M (d w) (v w) t (o w) (b w) (g w) (a w) (j w) (x w) (y w) (z w) (p w)) :=
  ((currentTest W hd.up hv.up hl.up hj.up hg.up Slot.new).and
    ((orderTest W ho.up.up Slot.new.up Slot.new).and
      ((Test.edge W hj.up.up.up Slot.new hb.up.up.up).and
        ((requestedTest W ht.up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new).and
          (findTest W Slot.new.up.up.up Slot.new.up.up Slot.new ha.up.up.up.up hx.up.up.up.up
            hy.up.up.up.up hz.up.up.up.up hp.up.up.up.up)).ex).ex).ex).ex
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
