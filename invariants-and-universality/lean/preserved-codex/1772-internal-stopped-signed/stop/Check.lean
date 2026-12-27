import IU1772AllStopped
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}


example (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (hv : V ∈ M) (s : Scale M D L V) :
    ∃ T E J X Y, ∃ d : Data M D L V T E J X Y,
      let P := d.bank.forcing
      Table M D L V D T E J ∧
      (∀ p, p ∈ P.carrier ↔ PrepGraph M D L V T E p) ∧
      (∀ p q, pair p q ∈ P.orderCode ↔
        PrepGraph M D L V T E p ∧ PrepGraph M D L V T E q ∧ PrepLe M D p q) ∧
      (∀ p : P.Conditions, P.le p d.initial) ∧
      (∀ p q : P.Conditions, P.le p q → P.le q p → p = q) ∧
      (∃ p q : P.Conditions, P.le q p ∧ ¬ P.le p q ∧ P.le p d.initial ∧ ¬ P.le d.initial p) ∧
      (∀ i, ∀ hi : i ∈ D, ∃ n t e, Labels L V T E i n t e ∧ D ∈ n ∧ Regular M n ∧
        Next M n t ∧ Next M t e ∧
        (∀ x, x ∈ (d.bank.site hi).carrier ↔ Prep M n t e x) ∧
        (∀ x y, pair x y ∈ (d.bank.site hi).orderCode ↔
          Prep M n t e x ∧ Prep M n t e y ∧ Stronger M x y) ∧
        (∀ p : P.Conditions, ∀ x : (d.bank.site hi).Conditions,
          (d.bank.site hi).le x (d.bank.read hi p) →
            P.le (d.bank.update hi p x) p ∧ d.bank.read hi (d.bank.update hi p x) = x)) ∧
      (∀ H, ∀ hh : H ∈ M, ∀ hs : H ⊆ D,
        Nonempty (Node P ≃o Node (d.bank.left hh hs) × Node (d.bank.right hh))) ∧
      (∀ G : Set P.Conditions, Generic P G →
        (∀ i, ∀ hi : i ∈ D, Generic (d.bank.site hi) (d.bank.read hi '' G)) ∧
        (∀ H, ∀ hh : H ∈ M, ∀ hs : H ⊆ D,
          Generic (d.bank.left hh hs) (d.bank.project hh hs '' G))) :=
  stopped_product B down h hv s

#check stopped_product
#check Data.stopped_criterion
#check Bank.forcing
#check Bank.carrier_read
#check Bank.order_read
#check Bank.factor
#check Bank.factor_codes
#check Bank.factor_functions
#check Bank.project_code
#check Bank.replace_cut
#check Bank.project_generic
#check Bank.site
#check Bank.read_code
#check Bank.update_code
#check Bank.update_complete
#check Bank.site_generic
#check Tier.off
#check prep_iff
#check stronger_iff
#check Data.true_labels
#check Data.carrier
#check Data.order
#check Data.strict_slot
#check Data.antisymm
#check target_iff
#print axioms stopped_product
end MixedBV.Ground.Relative.Native
end
