import IU1772AdmissibleSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def traces (W : Space M) (P Q t F : ZFSet.{u}) :=
  pairSep (fun x p => Forces M P Q p
    (push (Branches.check W P x) (push (Branches.check W P t) (fun _ => F))) (traceFormula W).code)
    (prod t t) P

def effect (W : Space M) (P Q A n t F : ZFSet.{u}) :=
  pull M (prod t t) A (windows M P n t (traces W P Q t F))

theorem actual (W : Space M) (B : GroundZF M) (P : InternalForcing M) (ht : t ∈ M) (N : Code P) :
    traces W P.carrier P.orderCode t N.raw = heights P B ht N := by
  apply ZFSet.ext
  intro x
  constructor
  · intro h
    obtain ⟨a,k,p,l,rfl,b⟩ := mem_pairSep.mp h
    rw [check_eq W B P (W.down (W.prod ht ht) k),check_eq W B P ht,
      trace_eq W (ground_space P B)] at b
    exact rel_pair.mpr ⟨k,l,b⟩
  intro h
  obtain ⟨a,k,p,l,rfl,b⟩ := mem_pairSep.mp h
  refine rel_pair.mpr ⟨k,l,?_⟩
  rw [check_eq W B P (W.down (W.prod ht ht) k),check_eq W B P ht,
    trace_eq W (ground_space P B)]
  exact b

theorem actual_effect (W : Space M) (B : GroundZF M) (P Q : InternalForcing M) (ht : t ∈ M)
    (N : Code P) :
    effect W P.carrier P.orderCode (together W P Q).carrier n t N.raw =
      lifted W P Q n t (heights P B ht N) := by
  rw [effect,actual W B P ht N]
  rfl

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def tracesTest (B : GroundZF M) (hp : Slot ctx p) (hq : Slot ctx q)
    (ht : Slot ctx t) (hf : Slot ctx f) (hy : Slot ctx y) :
    Test ctx (fun v => y v = traces W (p v) (q v) (t v) (f v)) := by
  refine onProd W ht ht (fun v z => y v = pairSep (fun x b => Forces M (p v) (q v) b
    (push (Branches.check W (p v) x) (push (Branches.check W (p v) (t v)) (fun _ => f v)))
    (traceFormula W).code) z (p v)) ?_
  have b : Bundle W ctx (fun v _ => f v) := fun _ => .direct hf
  exact relationTest W Slot.new hp.up hy.up
    (fun v x b => Forces M (p v.2) (q v.2) b
      (push (Branches.check W (p v.2) x) (push (Branches.check W (p v.2) (t v.2)) (fun _ => f v.2)))
      (traceFormula W).code)
    (argumentTest B _ hp.up.up.up hq.up.up.up Slot.new
      ((b.more (.old hp ht)).up.up.up.more (.old hp.up.up.up Slot.new.up)))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
