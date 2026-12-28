import IU1772PrefixWire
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

def Step (M D V t O R B H i f Y : ZFSet.{u}) :=
  ∃ C ∈ M, C = current M D V (letters t) i f ∧
  ∃ A ∈ M, A = pairSep (StepLe M O) C C ∧
  ∃ K ∈ M, pair i K ∈ B ∧ Action M D t i C A R K H Y

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W

def actionTest (hd : Slot ctx d) (ht : Slot ctx (fun _ => t))
    (hl : Slot ctx (fun _ => letters t)) (hx : Slot ctx (fun _ => prod t t))
    (hi : Slot ctx i) (hc : Slot ctx c) (ho : Slot ctx o) (hr : Slot ctx r)
    (hk : Slot ctx k) (hh : Slot ctx h) (hy : Slot ctx y) :
    Test ctx (fun v => Action M (d v) t (i v) (c v) (o v) (r v) (k v) (h v) (y v)) :=
  ((wireTest W hx.up hc.up hr.up hi.up Slot.new).and
    ((requestedTest W hx.up.up hc.up.up hk.up.up Slot.new).and
      ((pullTest W hx.up.up.up hc.up.up.up hh.up.up.up Slot.new).and
        (gateTest W hd.up.up.up hc.up.up.up ho.up.up.up Slot.new.up.up Slot.new.up
          Slot.new ht.up.up.up hl.up.up.up hi.up.up.up hy.up.up.up)).ex).ex).ex

def stepTest (hd : Slot ctx d) (hv : Slot ctx w) (ht : Slot ctx (fun _ => t))
    (hl : Slot ctx (fun _ => letters t)) (hx : Slot ctx (fun _ => prod t t))
    (ho : Slot ctx o) (hr : Slot ctx r) (hb : Slot ctx b) (hh : Slot ctx h)
    (hi : Slot ctx i) (hf : Slot ctx f) (hy : Slot ctx y) :
    Test ctx (fun v => Step M (d v) (w v) t (o v) (r v) (b v) (h v) (i v) (f v) (y v)) :=
  ((currentTest W hd.up hv.up hl.up hi.up hf.up Slot.new).and
    ((orderTest W ho.up.up Slot.new.up Slot.new).and
      ((Test.edge W hi.up.up.up Slot.new hb.up.up.up).and
        (actionTest W hd.up.up.up ht.up.up.up hl.up.up.up hx.up.up.up
          hi.up.up.up Slot.new.up.up Slot.new.up hr.up.up.up Slot.new hh.up.up.up hy.up.up.up)).ex).ex).ex
end

theorem defined_step (W : Space M) (em : e ∈ M) (dm : D ∈ M) (vm : V ∈ M) (tm : t ∈ M)
    (om : O ∈ M) (rm : R ∈ M) (bm : B₀ ∈ M) (hm : H ∈ M) :
    Defined M e V (Step M D V t O R B₀ H) := by
  intro A am
  have v := (((((((two bm hm).cons rm).cons om).cons (W.prod tm tm)).cons
    (letters_mem W tm)).cons tm).cons vm).cons dm
  exact relation W (W.prod em am) vm v _
    (splitTest W Slot.new.up (fun w i f => Step M D V t O R B₀ H i f w.1)
      (stepTest W (t := t) (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up
        (parameter v 5).up.up.up.up (parameter v 6).up.up.up.up (parameter v 7).up.up.up.up
        (parameter v 8).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
