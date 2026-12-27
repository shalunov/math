import CauchyRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G E : GroupCode M) {Q R d b z u U f P N : M.obj}

def ReadsProximity (U b u : M.obj) :=
  ∀ x y, M.mem x E.carrier → M.mem y E.carrier → ∀ r : Radius M,
    r.small u x y → Large M U (fun i => r.small b (M.app x i) (M.app y i))

def Approximation (M : ZFCModel.{0}) (U b f P N y : M.obj) :=
  ∀ n, M.mem n M.omega → Large M U (fun i =>
    Test M b (M.app (M.app f (M.succ (M.app N n))) i) (M.app y i) (M.app P n))

theorem row_approximation (q : Fractions M Q) (p : M.Map P M.omega Q)
    (m : M.Map f M.omega E.carrier) (c : M.Map N M.omega M.omega)
    (v : TailControl M P u f N) (o : FreeOmega M U)
    (rows : ∀ x, M.mem x E.carrier → M.Map x M.omega G.carrier)
    (pro : ReadsProximity E U b u) :
    ∃ y, M.Map y M.omega G.carrier ∧ Approximation M U b f P N y := by
  obtain ⟨L,t⟩ := ball_probes p c m rows b
  have step : ∀ k, M.mem k M.omega → ∃ g, M.Map g M.omega G.carrier ∧
      ∀ n, M.mem n k → Large M U (fun i => Probe M L n i (M.app g i)) := by
    intro k hk
    obtain ⟨j,hj,h⟩ := omega_bound (finite_nat hk) (M.omega_ord.1 _ hk) c
    have sj := (m.2 _ hj).1
    have gj := rows _ sj
    refine ⟨_,gj,?_⟩
    intro n hn
    have nn := M.omega_ord.1 _ hk _ hn
    have sn := M.laws.infinity.1.2 _ (c.2 _ nn).1
    obtain ⟨r,e⟩ := (q _).mp (p.2 _ nn).1
    have k' := v n nn _ _ sn hj ((M.mem_succ _ _).mpr (.inr rfl)) (h _ hn)
    rw [← e] at k'
    obtain ⟨B,s,g⟩ := pro _ _ (m.2 _ sn).1 sj r (test_iff.mp k')
    refine ⟨B,s,?_⟩
    intro i hi
    have a := o.ultra.sub s _ hi
    apply (t _ _ _ nn a (gj.2 _ a).1).mpr
    rw [← e]
    exact test_iff.mpr (g _ hi)
  obtain ⟨y,my',l⟩ := diagonal o ⟨_,G.unit_mem⟩ step
  refine ⟨y,my',?_⟩
  intro n hn
  obtain ⟨B,s,k⟩ := l _ hn
  refine ⟨B,s,?_⟩
  intro i hi
  have b' := o.ultra.sub s _ hi
  exact (t _ _ _ hn b' (my'.2 _ b').1).mp (k _ hi)

theorem row_bound (q : Fractions M Q) (p : M.Map P M.omega Q)
    (m : M.Map f M.omega E.carrier) (c : M.Map N M.omega M.omega)
    (o : MaxFIP M M.omega U) (h : CutNorm G Q R z d) (v : NormDistance G d b)
    (rows : ∀ x, M.mem x E.carrier → M.Map x M.omega G.carrier)
    (bound : ∀ x, M.mem x E.carrier → BoundedRow M U d x)
    {y : M.obj} (my' : M.Map y M.omega G.carrier) (e : Approximation M U b f P N y) :
    BoundedRow M U d y := by
  have k := M.laws.infinity.1.1
  have j := (m.2 _ (M.laws.infinity.1.2 _ (c.2 _ k).1)).1
  obtain ⟨r,t⟩ := (q _).mp (p.2 _ k).1
  obtain ⟨a,g⟩ := bound _ j
  obtain ⟨s,l⟩ := radius_sum_exists a r
  obtain ⟨B,u,w⟩ := g.both (e _ k) o
  refine ⟨s,B,u,?_⟩
  intro i hi
  have m' := o.sub u _ hi
  have x := ((rows _ j).2 _ m').1
  have z' := (my'.2 _ m').1
  have t' := (w _ hi).2
  rw [← t] at t'
  have d' := h.sum G x (delta_mem G x z') l (w _ hi).1 ((v _ _ x z' r).mp (test_iff.mp t'))
  unfold difference at d'
  let a' := M.app (M.app f (M.succ (M.app N M.empty))) i
  rw [← assoc G x (inverse_mem G x) z',
    (show G.prod a' (G.inverse a') = G.id from (G.inv_law _ x).2),
    (show G.prod G.id (M.app y i) = M.app y i from (G.unit_law _ z').1)] at d'
  exact d'

end IU1796.History
