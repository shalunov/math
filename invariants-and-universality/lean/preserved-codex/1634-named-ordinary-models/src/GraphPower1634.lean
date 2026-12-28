import BasePower1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H τ r : ZFSet.{u}} {P : Plain M a b c}
    (v : Levels M l a b c t) {Q R : InternalForcing M}
    {G : Set R.Conditions} (C : Comparison P O H) (s : LowerSigns P.locked c b O H)

include B in
theorem Above.many (h : Above Q R) (am : a ∈ M) (cm : c ∈ M) (g : Generic R G)
    (m : ManySubsets (extension Q (restrictFilter Q G)) a c) :
    ManySubsets (extension R G) a c := by
  obtain ⟨x,u,y,w,t,v,j⟩ := m
  exact ⟨x,h.subsets B g (B.space.prod cm cm) u t,
    y,h.subsets B g (B.space.prod cm am) w v,t,v,j⟩

include B v C s in
theorem graph_many {K : Set C.graph.Conditions} (g : Generic C.graph K) :
    ManySubsets (extension C.graph K) a c := by
  have h := graph_projection B s C
  exact h.many B v.first.1 v.third.1 g (locked_many B v (P := P) (h.generic B.space g))

include B v C s in
theorem final_many (h : Above C.graph R) (g : Generic R G) :
    ManySubsets (extension R G) a c :=
  h.many B v.first.1 v.third.1 g (graph_many B v C s (h.generic B.space g))

include B v in
theorem power_of_many (g : Generic R G) (m : ManySubsets (extension R G) a c)
    (k : Chain R b) (z : AtMost M c R.carrier) : PowerSize (extension R G) a c := by
  have inc := stock_in_extension R g B.axioms.basic
  have r := generic_space B.axioms g
  obtain ⟨X,x⟩ := r.power (inc v.first.1)
  have upper := k.power_bound B (v.steps B).2.2 z ((v.steps B).2.1.smaller B) g x
  obtain ⟨H,h,W,w,_,_,total,sep⟩ := m
  have l := (v.steps B).2.2.square B
  have lower := word_index r (inc v.first.1) (inc v.third.1) x w h l.inf.1.1
    (l.nat omega_zero) total sep
  exact ⟨X,x.1,fun z h => (x.2 z).trans ((and_iff_right h).trans Iff.rfl),
    internal_balance r x.1 (inc v.third.1) upper lower⟩

include B v C s in
theorem graph_powers (k : Chain C.graph b) {K : Set C.graph.Conditions} (g : Generic C.graph K) :
    PowerSize (extension C.graph K) a c :=
  power_of_many B v g (graph_many B v C s g) k (stage_size B v C)

include B v C s in
theorem continuation_power (A : Continuation C τ r)
    (k : Chain A.full b) {K : Set A.full.Conditions} (g : Generic A.full K) :
    PowerSize (extension A.full K) a c :=
  power_of_many B v g (final_many B v C s A.above g) k (continuation_size B v C A)

include B v C s in
theorem comparison_power (k : Chain C.full b) {K : Set C.full.Conditions} (g : Generic C.full K) :
    PowerSize (extension C.full K) a c :=
  power_of_many B v g (final_many B v C s C.ending.above g) k (comparison_size B v C)

end IU1634.Internal
