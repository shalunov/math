import IU1772WiresLow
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
def Ticket (M D V t O B₀ Γ A a b p : ZFSet.{u}) :=
  ∃ j ∈ M, ∃ x ∈ M, ∃ z ∈ M, ∃ y ∈ M, ∃ w ∈ M,
    a = pair j (image x z) ∧ b = pair j (image y w) ∧ Low M D V t O B₀ Γ A j x y z p

def tickets (M D V t O B₀ Γ A E C : ZFSet.{u}) :=
  pairSep (fun u p => split M u fun a b => Ticket M D V t O B₀ Γ A a b p) (prod E E) C

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {d v o b g a p c l : α → ZFSet.{u}}

def ticketTest (W : Space M) (hd : Slot ctx d) (hv : Slot ctx v)
    (hl : Slot ctx (fun _ => letters t)) (ht : Slot ctx (fun _ => prod t t))
    (ho : Slot ctx o) (hb : Slot ctx b) (hg : Slot ctx g) (ha : Slot ctx a)
    (hc : Slot ctx c) (hj : Slot ctx l) (hp : Slot ctx p) :
    Test ctx (fun w => Ticket M (d w) (v w) t (o w) (b w) (g w) (a w) (c w) (l w) (p w)) :=
  ((entryShape W Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up hc.up.up.up.up.up).and
    ((entryShape W Slot.new.up.up.up.up Slot.new.up Slot.new hj.up.up.up.up.up).and
      (lowTest W (t := t) hd.up.up.up.up.up hv.up.up.up.up.up hl.up.up.up.up.up ht.up.up.up.up.up ho.up.up.up.up.up hb.up.up.up.up.up hg.up.up.up.up.up ha.up.up.up.up.up
        Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new.up.up hp.up.up.up.up.up))).ex.ex.ex.ex.ex
end

theorem tickets_mem (W : Space M) (dm : D ∈ M) (vm : V ∈ M) (tm : t ∈ M)
    (om : O ∈ M) (bm : B₀ ∈ M) (gm : Γ ∈ M) (am : A ∈ M) (em : E ∈ M) (cm : C ∈ M) :
    tickets M D V t O B₀ Γ A E C ∈ M := by
  have v := ((((((two gm am).cons bm).cons om).cons (W.prod tm tm)).cons
    (letters_mem W tm)).cons vm).cons dm
  exact relation W (W.prod em em) cm v _
    (splitTest W Slot.new.up (fun w a b => Ticket M D V t O B₀ Γ A a b w.1)
      (ticketTest W (t := t) (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up (parameter v 5).up.up.up.up (parameter v 6).up.up.up.up (parameter v 7).up.up.up.up
        Slot.new.up Slot.new Slot.new.up.up))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
