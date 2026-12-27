import GraphCodes1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
/- g.one and g.two are represented by their incidence sets.
Only proper prefixes of the current entries are looked up. -/
variable {A : Type (u+1)} {e : Env M A} (U : Space M)
    {i a b g p z h r v k t : A → ZFSet.{u}}

def tripleTest (hi : Slot e i) (ha : Slot e a) (hp : Slot e p) (hg : Slot e g) :
    Test e (fun w => pair (pair (i w) (a w)) (p w) ∈ g w) :=
  markTest U hi ha hp hg

def quadTest (hi : Slot e i) (ha : Slot e a) (hb : Slot e b) (hp : Slot e p) (hg : Slot e g) :
    Test e (fun w => pair (pair (pair (i w) (a w)) (b w)) (p w) ∈ g w) := by
  apply (Test.ex ((Test.pairIs U hi.up ha.up Slot.new).and
    (tripleTest U Slot.new hb.up hp.up hg.up))).iff_of
  intro w hw
  constructor
  · rintro ⟨y,_,hy,h⟩
    dsimp only at hy h
    rwa [hy] at h
  exact fun h => ⟨_,U.pairing (hi.inside hw) (ha.inside hw),rfl,h⟩

def Cut (M i r z : ZFSet.{u}) :=
  z ⊆ r ∧ ∀ j ∈ M, ∀ b ∈ M, pair j b ∈ r → (pair j b ∈ z ↔ j ∈ i)

def cutTest (hi : Slot e i) (hr : Slot e r) (hz : Slot e z) :
    Test e (fun w => Cut M (i w) (r w) (z w)) :=
  (subtest U hz hr).and (Test.all (Test.all
    ((Test.edge U Slot.new.up Slot.new hr.up.up).imp
      ((Test.edge U Slot.new.up Slot.new hz.up.up).iff (Test.mem Slot.new.up hi.up.up)))))

def Allows (M O H p g r i a : ZFSet.{u}) :=
  ∃ z ∈ M, Cut M i r z ∧ ∃ d ∈ M, d = pair g z ∧ ∃ q ∈ M, q = pair p d ∧
    pair (pair i a) q ∈ O ∧
    ∀ b ∈ M, pair i b ∈ r → pair (pair (pair i a) b) q ∈ H

def allowsTest (ho : Slot e v) (hh : Slot e h) (hp : Slot e p) (hg : Slot e g)
    (hr : Slot e r) (hi : Slot e i) (ha : Slot e a) :
    Test e (fun w => Allows M (v w) (h w) (p w) (g w) (r w) (i w) (a w)) :=
  Test.ex ((cutTest U hi.up hr.up Slot.new).and (Test.ex
    ((Test.pairIs U hg.up.up Slot.new.up Slot.new).and (Test.ex
      ((Test.pairIs U hp.up.up.up Slot.new.up Slot.new).and
        ((tripleTest U hi.up.up.up ha.up.up.up Slot.new ho.up.up.up).and
          (Test.all ((Test.edge U hi.up.up.up.up Slot.new hr.up.up.up.up).imp
            (quadTest U hi.up.up.up.up ha.up.up.up.up Slot.new Slot.new.up hh.up.up.up.up)))))))))

def Legal (M O H p g r : ZFSet.{u}) :=
  ∀ i ∈ M, ∀ a ∈ M, pair i a ∈ r → Allows M O H p g r i a

def legalTest (ho : Slot e v) (hh : Slot e h) (hp : Slot e p) (hg : Slot e g) (hr : Slot e r) :
    Test e (fun w => Legal M (v w) (h w) (p w) (g w) (r w)) :=
  Test.all (Test.all ((Test.edge U Slot.new.up Slot.new hr.up.up).imp
    (allowsTest U ho.up.up hh.up.up hp.up.up hg.up.up hr.up.up Slot.new.up Slot.new)))

def Live (M O H p d : ZFSet.{u}) :=
  ∃ g ∈ M, ∃ r ∈ M, d = pair g r ∧ Legal M O H p g r

def liveTest (ho : Slot e v) (hh : Slot e h) (hp : Slot e p) (hd : Slot e r) :
    Test e (fun w => Live M (v w) (h w) (p w) (r w)) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hd.up.up).and
    (legalTest U ho.up.up hh.up.up hp.up.up Slot.new.up Slot.new)))

def Support (M S V K r : ZFSet.{u}) := r ∈ M ∧ r ⊆ prod S (atoms V) ∧ Small M K r

include U in
theorem supports {S V K : ZFSet.{u}} (hs : S ∈ M) (hv : V ∈ M) (hk : K ∈ M)
    (hz : (∅ : ZFSet.{u}) ∈ M) : ∃ D ∈ M, ∀ r, r ∈ D ↔ Support M S V K r := by
  obtain ⟨X,hX,x⟩ := U.power (U.prod hs (atoms_in U hv hz))
  have v := two hk hk
  obtain ⟨D,hD,d⟩ := select U hX v (smallTest U (parameter v 0) input)
  exact ⟨D,hD,fun r => by rw [d,x]; exact and_assoc⟩

def StageCode (M C S V K O H x : ZFSet.{u}) :=
  ∃ p ∈ C, ∃ g, GraphCode M V K g ∧ ∃ r, Support M S V K r ∧
    x = pair p (pair g r) ∧ Legal M O H p g r

include U in
theorem stageSet {S V K O H C : ZFSet.{u}} (hs : S ∈ M) (hv : V ∈ M) (hk : K ∈ M)
    (hz : (∅ : ZFSet.{u}) ∈ M) (ho : O ∈ M) (hh : H ∈ M) (hc : C ∈ M) :
    ∃ D ∈ M, ∀ x, x ∈ D ↔ StageCode M C S V K O H x := by
  obtain ⟨W,hw,w⟩ := graphs U hv hk
  obtain ⟨E,he,j⟩ := supports U hs hv hk hz
  have d := U.prod hw he
  have v := two ho hh
  have v' := (v.cons d).cons hc
  let D := relation C (prod W E) (Live M O H)
  have h : D ∈ M := relation_mem U hc d v
    (liveTest U (parameter v' 2).up.up (parameter v' 3).up.up Slot.new.up Slot.new)
  refine ⟨D,h,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨_,p,hp,t,ht,rfl,g,_,r,_,rfl,l⟩ := mem_sep.mp hx
    exact ⟨p,hp,g,(w g).mp (pair_mem_prod.mp ht).1,r,(j r).mp (pair_mem_prod.mp ht).2,rfl,l⟩
  rintro ⟨p,hp,g,hg,r,hr,rfl,l⟩
  exact rel_mem.mpr ⟨hp,pair_mem_prod.mpr ⟨(w g).mpr hg,(j r).mpr hr⟩,
    g,U.down hw ((w g).mpr hg),r,hr.1,rfl,l⟩

end IU1634.Internal
