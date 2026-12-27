import ComparisonOrders1634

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

/- Ground orders and genuine hereditary readings, up to the choice
of signed incidence sets, winning table name and enumerating roster.
These existence results do not assert preservation or universality. -/
variable {l a b c t O H τ r : ZFSet.{u}} {D : Plain M a b c}
    (C : Comparison D O H)

structure Continuation (C : Comparison D O H) (τ r : ZFSet.{u}) where
  full : InternalForcing M
  f : ZFSet.{u}
  data_mem : f ∈ M
  decide : Decision C.graph τ b f
  pair : IsPair C.graph b f r full
  above : Above C.graph full
  initial : Nonempty full.Conditions
  copy : ZFSet.{u}
  bits : ZFSet.{u}
  weights : ZFSet.{u}
  finalHost : SameHost C.graph full b C.host copy
  reals : BitRead full b bits
  tests : Weights full weights

theorem continuation_exists (B : Ground M l) (v : Levels M l a b c t)
    (ht : τ ∈ M) (hn : HereditaryName C.graph τ) (hr : r ∈ M) :
    Nonempty (Continuation C τ r) := by
  obtain ⟨f,hf,d⟩ := decision_exists C.graph B.axioms v.second.1 ht
  obtain ⟨R,k⟩ := pair_order B.space C.graph B.nat v.second.1 B.bits hf hr
  have u := IsPair.above B.space k (d.stable B.axioms v.second.1 ht hn)
  obtain ⟨p⟩ := C.initial
  obtain ⟨y,hy⟩ := C.middle.lift B.axioms v.second.1 u
  obtain ⟨z,hz⟩ := pair_bits k B.axioms B.nat v.second.1 B.bits
  obtain ⟨w,hw⟩ := weights_exist B.axioms B.nat B.bits R
  exact ⟨⟨R,f,hf,d,k,u,⟨⟨_,k.empty B.nat p⟩⟩,y,z,w,hy,hz,hw⟩⟩

theorem common_graph (A : Continuation C τ r)
    {G : Set C.full.Conditions} {K : Set A.full.Conditions}
    (g : Generic C.full G) (k : Generic A.full K)
    (e : C.ending.left G = restrictFilter C.graph K) :
    val C.full G C.copy = val A.full K A.copy :=
  same_initial C.finalHost A.finalHost g k ((C.ending.project_eq g).trans e)

theorem continuation_read (B : Ground M l) (v : Levels M l a b c t)
    (ht : τ ∈ M) (hn : HereditaryName C.graph τ) (A : Continuation C τ r)
    {G : Set A.full.Conditions} (g : Generic A.full G) :
    Generic C.graph (restrictFilter C.graph G) ∧
    val A.full G A.copy = val C.graph (restrictFilter C.graph G) C.host ∧
    val A.full G A.copy ∈ extension A.full G ∧ Simple b (val A.full G A.copy) ∧
    (∀ x ∈ prod b b, ∀ y ∈ b, pair x y ∈ val C.graph (restrictFilter C.graph G) τ ↔
      ∃ p ∈ restrictFilter C.graph G, pair (pair p.val x) y ∈ A.f) ∧
    Bank (extension A.full G) b (val A.full G A.bits) ∧
    val A.full G A.weights ∈ extension A.full G ∧
    ∃ Y F, StageFunction (extension A.full G) (val A.full G A.weights) Y F ∧ AllFSigma F Y := by
  obtain ⟨q,m,s⟩ := A.finalHost.2 g
  exact ⟨q,A.finalHost.1.2.2 g,m,s,fun _ hx _ hy => A.decide.read B.axioms v.second.1 ht hn q hx hy,
    A.reals.2.2.1 g,reads_mem _ A.tests,weights_fsigma B.axioms B.nat B.bits A.tests g⟩

theorem internal_orders (B : Ground M l) :
    ∃ a b c t, Levels M l a b c t ∧ Nonempty (FirstStages M a c t) ∧
      ∃ D : Plain M a b c, ∀ O ∈ M, ∀ H ∈ M, ∃ C : Comparison D O H,
        ∀ τ ∈ M, HereditaryName C.graph τ → ∀ r ∈ M, Nonempty (Continuation C τ r) := by
  obtain ⟨a,b,c,t,v⟩ := Ground.levels B
  obtain ⟨D⟩ := plain_exists B v
  refine ⟨a,b,c,t,v,m3_exists B v,D,fun O hO H hH => ?_⟩
  obtain ⟨C⟩ := comparison_exists B v D hO hH
  exact ⟨C,fun _ ht hn _ hr => continuation_exists C B v ht hn hr⟩


end IU1634.Internal
