import ReindexSquare1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {G : Set R.Conditions}
  {V r X c F : ZFSet.{u}} {holds : ZFSet.{u} → Prop}

def PackedAll (N V J F : ZFSet.{u}) (test : ZFSet.{u} → Prop) :=
  Injects (prod V grid) V J ∧ IsFunc (prod V V) V F ∧
    ∀ Y ∈ N, PackedGuest N V J F Y test

include B in
theorem transfer_guests (w : TailLaw P R G X holds) (g : Generic R G) (v : StepBound M V c)
    (k : Roster M V X r) (u : AtMost M c R.carrier)
    (h : UniversalSquare (extension P (restrictFilter P G)) V F) :
    F ∈ extension R G ∧ ∃ J ∈ extension R G,
      PackedAll (extension R G) V J F (Accepted X r holds) := by
  have a := v.base
  have j := w.above.generic B.space g
  have inc := stock_in_extension P j B.axioms.basic
  have m := B.space.prod a.mem a.mem
  obtain ⟨J,jm,E,em,d⟩ := grid_index B a
  refine ⟨w.above.subsets B g (B.space.prod m a.mem) h.1 h.2.1.1,J,
    stock_in_extension R g B.axioms.basic jm,d.1,h.2.1,?_⟩
  intro Y y
  obtain ⟨H,hm,t⟩ := guest_lift B w g a k (v.square B) u ((request_bound B a).up B v) y
  obtain ⟨L,lm,T,tm,o,i,q⟩ := indexed_table (generic_space B.axioms j) (inc a.mem) (inc B.nat)
    (a.nat omega_zero) (inc em) d h hm t
  exact ⟨L,w.above.subsets B g m lm o.1,T,w.above.subsets B g m tm i.1,o,i,q⟩

include B in
theorem stream_code : Below M (prod grid omega) omega := by
  have w := B.omega_square
  exact (((w.self B).times B (w.self B) w).times B (w.self B) w).2

end IU1634.Internal
