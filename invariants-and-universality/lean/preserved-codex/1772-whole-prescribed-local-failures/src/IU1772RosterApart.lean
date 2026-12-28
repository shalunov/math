import IU1772CaptureSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Opposed (C O p q : ZFSet.{u}) := ¬ ∃ r ∈ C, pair r p ∈ O ∧ pair r q ∈ O

def More (C O X i f p : ZFSet.{u}) :=
  p ∈ X ∧ ∀ j ∈ i, ∀ q ∈ C, pair j q ∈ f → Opposed C O p q

def Maximal (C O X A : ZFSet.{u}) :=
  A ⊆ X ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → Opposed C O p q) ∧
    ∀ p ∈ X, ∃ q ∈ A, ¬ Opposed C O p q

section
variable {α : Type (u+1)} {a : Env M α} {d l h b g r : α → ZFSet.{u}} (W : Space M)
include W

def apartTest (hc : Slot a d) (ho : Slot a l) (hp : Slot a h) (hq : Slot a b) :
    Test a (fun v => Opposed (d v) (l v) (h v) (b v)) :=
  (Test.someIn W hc ((Test.edge W Slot.new hp.up ho.up).and
    (Test.edge W Slot.new hq.up ho.up))).not

def moreTest (hc : Slot a d) (ho : Slot a l) (hx : Slot a h) (hi : Slot a b)
    (hf : Slot a g) (hp : Slot a r) :
    Test a (fun v => More (d v) (l v) (h v) (b v) (g v) (r v)) :=
  (Test.mem hp hx).and (Test.every W hi (Test.every W hc.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).imp
      (apartTest W hc.up.up ho.up.up hp.up.up Slot.new))))
end

theorem more_defined (W : Space M) (P : InternalForcing M) (em : e ∈ M) (xm : X ∈ M) :
    Defined M e P.carrier (More P.carrier P.orderCode X) := by
  intro Y ym
  have v := (two P.carrier_mem P.order_mem).cons xm
  exact relation W (W.prod em ym) P.carrier_mem v _
    (splitTest W Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f =>
      More P.carrier P.orderCode X i f w.1)
      (moreTest W (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up
        (parameter v 0).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

theorem disjoint {P : InternalForcing M} 
    (k : Governed i P.carrier f (More P.carrier P.orderCode X))
    (a : pair j p ∈ f) (b : pair l q ∈ f) (lt : l ∈ j) :
    Opposed P.carrier P.orderCode p q := by
  obtain ⟨ji,_⟩ := pair_mem_prod.mp (k.1.1 a)
  have qc := (pair_mem_prod.mp (k.1.1 b)).2
  exact (k.2 j ji p a).2 l lt q qc (part_pair.mpr ⟨b,lt,qc⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
end
