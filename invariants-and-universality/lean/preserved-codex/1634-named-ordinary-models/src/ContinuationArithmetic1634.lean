import RecordRead1634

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
    (v : Levels M l a b c t) (C : Comparison P O H) (s : LowerSigns P.locked c b O H)
    (A : Continuation C τ r) {G : Set A.full.Conditions}

include B v C s in
theorem continuation_index (g : Generic A.full G) : RealIndex A.full G b := by
  have u := generic_space B.axioms g
  have inc := stock_in_extension A.full g B.axioms.basic
  have a := (v.steps B).2.1
  have k := a.square B
  have z := (v.steps B).2.2.square B
  have m := records_size B a
  have w := stage_closed B v C s
  obtain ⟨Y,y,⟨f,fm,i⟩,l⟩ := a.countable B (B.space.prod B.nat m.1)
    (k.mul B B.nat m.1 (k.omega_le B) m.2)
  obtain ⟨X,q⟩ := u.power (inc B.nat)
  obtain ⟨D,dm,e⟩ := record_filter B A.pair k.mem g
  obtain ⟨F,j,h⟩ := index_subsets u q (inc y) (inc k.mem) (inc B.nat) k.inf.1.1
    ⟨f,inc fm,i⟩ dm (by
      intro x b
      obtain ⟨S,sm,sub,r,a⟩ := record_read B A.pair A.above g w k.mem z (continuation_size B v C A)
        e ((q.2 _).mp b).1
      exact ⟨S,(l S).mpr ⟨sm,sub,r⟩,a⟩)
  obtain ⟨ρ,tm,tn,rfl⟩ := (mem_extension A.full G _).mp j
  refine ⟨ρ,tm,tn,?_,fun _ _ _ => func_single h.1,h.2⟩
  intro σ sm sn sub
  obtain ⟨j,a,_⟩ := h.1.2 _ ((q.2 _).mpr
    ⟨(mem_extension A.full G _).mpr ⟨σ,sm,sn,rfl⟩,sub⟩)
  exact ⟨j,(pair_mem_prod.mp (h.1.1 a)).2,a⟩

include B v C s in
theorem continuation_continuum (g : Generic A.full G) : PowerSize (extension A.full G) omega b :=
  (bank_iff B.axioms g v.second.1 (A.reals.2.2.1 g)).mpr (continuation_index B v C s A g)

include B v C s in
theorem positive_arithmetic (g : Generic A.full G)
    (n : NoCollapse C.graph (restrictFilter C.graph G) b) (k : Chain C.graph b) :
    DisplayLow (extension A.full G) a b c := by
  have u := (tail_chains B v C k A).2
  exact (display_iff B v g (A.reals.2.2.1 g)).mpr
    ⟨continuation_first B v C s A g,continuation_second B v C s A g n,
      u.preserve B v.second.1 (v.steps B).2.2 (B.idBound v.second.1) g,
      continuation_index B v C s A g,continuation_power B v C s A u g⟩

end IU1634.Internal
