import PureCollection1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {G : Set P.Conditions} (g : Generic P G)
  {x y σ T : ZFSet.{u}}

variable {A : Type (u+1)} {e : Env M A} (U : Space M) {C F O i z : A → ZFSet.{u}}

def testCheckGraph (hc : Slot e C) (hf : Slot e F) :
    Test e (fun w => CheckFormula.Valid M (C w) (F w)) :=
  (Test.every U hf (Test.ex (Test.ex (Test.and (Test.pairIs U Slot.new.up Slot.new Slot.new.up.up)
          (Test.and (Test.every U Slot.new.up (Test.ex (Test.edge U Slot.new.up Slot.new hf.up.up.up.up.up)))
            (Test.all (Test.iff (Test.mem Slot.new Slot.new.up)
                (Test.someIn U Slot.new.up.up (Test.ex (Test.and (Test.edge U Slot.new.up Slot.new hf.up.up.up.up.up.up)
                      (Test.someIn U hc.up.up.up.up.up.up (Test.pairIs U Slot.new.up Slot.new Slot.new.up.up.up))))))))))))

def GroundValueAt (M C O i y : ZFSet.{u}) :=
  ∃ s ∈ M, ∃ p ∈ M, i = pair s p ∧ ∃ F ∈ M, CheckFormula.Valid M C F ∧
    ∃ t ∈ M, pair y t ∈ F ∧ EqFormula.Forced M C O p t s

def testGroundValue (hc : Slot e C) (ho : Slot e O) (hi : Slot e i) (hy : Slot e z) :
    Test e (fun w => GroundValueAt M (C w) (O w) (i w) (z w)) :=
  (Test.ex (Test.ex (Test.and (Test.pairIs U Slot.new.up Slot.new hi.up.up)
        (Test.ex (Test.and (testCheckGraph U hc.up.up.up Slot.new)
            (Test.ex (Test.and (Test.edge U hy.up.up.up.up Slot.new Slot.new.up)
                (testFE U hc.up.up.up.up ho.up.up.up.up Slot.new.up.up Slot.new Slot.new.up.up.up))))))))

include B in
theorem ground_value_iff (p : P.Conditions) (m : σ ∈ M) (n : y ∈ M) :
    GroundValueAt M P.carrier P.orderCode (pair σ p.val) y ↔
      Force P p (Query P σ y) (.eq 0 1) := by
  have a := B.axioms.basic.checkFragment P
  constructor
  · rintro ⟨s,_,r,_,e,F,_,h,t,_,u,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [CheckFormula.value_eq P a.toGroundBase h u] at k
    exact k
  intro k
  obtain ⟨F,fm,h,t,tm,r⟩ := checkGraph P a n
  obtain rfl := CheckFormula.value_eq P a.toGroundBase h r
  exact ⟨σ,m,_,P.down P.carrier_mem p.property,rfl,F,fm,h,_,tm,r,k⟩

include B g in
theorem ground_value_truth (m : σ ∈ M) (h : HereditaryName P σ) (n : y ∈ M) :
    y = val P G σ ↔ ∃ p ∈ G, GroundValueAt M P.carrier P.orderCode (pair σ p.val) y := by
  have u : val P G (checkName P y) = val P G σ ↔ ∃ p ∈ G, Force P p (Query P σ y) (.eq 0 1) :=
    forcing_truth B.axioms g (.eq 0 1) (query_names P B.axioms m h n)
  rw [val_checkName P G g.nonempty] at u
  exact u.trans (exists_congr fun p => and_congr_right fun _ => (ground_value_iff B p m n).symm)

include B g in
theorem old_elements_bound (c : ModelCollection M) (m : x ∈ extension P G) :
    ∃ Y ∈ M, ∀ y ∈ x, y ∈ M → y ∈ Y := by
  obtain ⟨T,tm,tn,s,_⟩ := name_hull B m
  have v := two P.carrier_mem P.order_mem
  have d := testGroundValue B.space (parameter v 0).up (parameter v 1).up input.up Slot.new
  obtain ⟨Y,ym,q⟩ := c (B.space.prod tm P.carrier_mem) v d.code
  refine ⟨Y,ym,?_⟩
  intro y hy n
  obtain ⟨t,ht,rfl⟩ := s _ hy
  have a := B.transitive tm ht
  obtain ⟨p,u,f⟩ := (ground_value_truth B g a (tn _ ht) n).mp rfl
  have r := pair_mem_prod.mpr ⟨ht,p.property⟩
  have b := B.transitive (B.space.prod tm P.carrier_mem) r
  obtain ⟨z,i,k⟩ := q _ r ⟨_,n,(d.sound (_,_) ⟨n,b⟩).mpr f⟩
  have w := B.transitive ym i
  have e := (ground_value_truth B g a (tn _ ht) w).mpr ⟨p,u,(d.sound (_,_) ⟨w,b⟩).mp k⟩
  exact e ▸ i

end IU1634.Internal
