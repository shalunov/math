import TraceRoster1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H τ r x y u v : ZFSet.{u}} {P : Plain M a b c}
    (k : Levels M l a b c t) {C : Comparison P O H} (A : Continuation C τ r)
    {G : Set A.full.Conditions}

include B k in
theorem continuation_trace (g : Generic A.full G) (sm : τ ∈ M) (sn : HereditaryName C.graph τ)
    (s : Roster M b (records M b) r) (h : pair x y ∈ prod b b)
    (l : RealRow (val A.full G A.bits) x u) (z : RealRow (val A.full G A.bits) y v) :
    (∃ n ∈ omega, TruthBit (extension A.full G) (val A.full G A.weights) n u v) ↔
      ∃ i ∈ b, pair (pair x y) i ∈ val C.graph (restrictFilter C.graph G) τ ∧
        ∃ d ∈ records M b, pair i d ∈ r ∧ RealizedRecord C.graph G d := by
  have e {n} (m : n ∈ omega) :=
    (trace_truth B A.pair g k.second.1 A.reals A.tests h m l z).trans
      (trace_record B A.pair A.above g k.second.1 m h A.decide sm sn)
  constructor
  · rintro ⟨n,m,a⟩
    obtain ⟨i,b,l,d,_,u,_,w⟩ := (e m).mp a
    exact ⟨_,b,l,_,(pair_mem_prod.mp (s.sub u)).2,u,w⟩
  rintro ⟨i,a,q,d,dm,f,o⟩
  obtain ⟨n,m,l⟩ := record_bounded B dm
  exact ⟨n,m,(e m).mpr ⟨i,a,q,_,B.transitive (records_size B (k.steps B).2.1).1 dm,f,l,o⟩⟩

include B k in
theorem winning_roster (C : Comparison P O H) (sm : τ ∈ M) (sn : HereditaryName C.graph τ) :
    ∃ r, Roster M b (records M b) r ∧ Nonempty (Continuation C τ r) := by
  have a := (k.steps B).2.1
  obtain ⟨r,s⟩ := roster_exists B (a.square B) (records_size B a)
  exact ⟨r,s,continuation_exists C B k sm sn s.mem⟩

end IU1634.Internal
