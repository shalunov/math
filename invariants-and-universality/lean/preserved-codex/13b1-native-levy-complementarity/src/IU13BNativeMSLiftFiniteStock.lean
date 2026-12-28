import IU13BNativeMSLiftFiniteSuccessor
import IU13BNativeFiniteInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.NativeProjection IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem native_finite_support_roster (M : ZFCModel.{0}) (k : M.obj) :
    ∃ B F, M.Map F M.omega B ∧
      ∀ n, M.mem n M.omega → SupportStock M n k (M.app F n) := by
  obtain ⟨D,d⟩ := M.cartesian M.omega k
  let B := M.power (M.power D)
  obtain ⟨F,f⟩ := M.relate M.omega B (M.env k)
    (fun s => SupportStock M (s 0) (s 2) (s 1))
    (by unfold SupportStock SupportMap; sets16410)
  change M.Rel M.omega B F (fun n X => SupportStock M n k X) at f
  obtain ⟨fm,fr⟩ := f.map (by
    intro n nw
    obtain ⟨X,x⟩ := M.map_space n k
    have ys : M.mem X B := (M.laws.power_spec _ _).mpr (fun t tx =>
      (M.laws.power_spec _ _).mpr (fun z zt => by
        have tm := (x _).mp tx
        obtain ⟨j,jj,rfl⟩ := tm.1 _ zt
        exact (d _).mpr ⟨j,_,M.omega_ord.1 _ nw _ jj,(tm.2 _ jj).1,rfl⟩))
    have sx : SupportStock M n k X := fun y => (x y).trans supportMap_iff.symm
    exact ⟨X,ys,sx,fun Y _ y => M.laws.ext _ _ (fun t => (y t).trans (sx t).symm)⟩)
  exact ⟨B,F,fm,fr⟩

theorem native_finite_support_check (e : Inclusion M E) {n k X : M.obj}
    (nw : M.mem n M.omega) (x : SupportStock M n k X) :
    SupportStock E (e.j n) (e.j k) (e.j X) := by
  intro t
  refine Iff.trans ?_ supportMap_iff.symm
  constructor
  · intro tX
    obtain ⟨u,ux,rfl⟩ := (e.members _ _).mp tX
    exact map_image e (supportMap_iff.mp ((x _).mp ux))
  · intro tMap
    obtain ⟨u,um,rfl⟩ := inclusion_finite_map_old e nw tMap
    exact (e.mem _ _).mpr ((x _).mpr (supportMap_iff.mpr um))

def NativeFiniteLiftAt (E : ZFCModel.{0}) (C J H n : E.obj) :=
  ∀ X G Q, E.atPair C n X → E.atPair J n G → E.atPair H n Q →
    ∀ D, E.mem D Q ↔ E.sub D X ∧ ∃ A, E.mem A G ∧ E.sub A D

theorem native_finite_lift_definable (E : ZFCModel.{0}) :
    E.D (fun s => NativeFiniteLiftAt E (s 1) (s 2) (s 3) (s 0)) := by
  unfold NativeFiniteLiftAt
  sets16410

private theorem one_mem (N : ZFCModel.{0}) (a x : N.obj) :
    N.mem a (N.singleton x) ↔ a = x :=
  (N.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))

private theorem check_singleton (e : Inclusion M E) (x : M.obj) :
    e.j (M.singleton x) = E.singleton (e.j x) := by
  apply E.laws.ext
  intro a
  rw [e.members,one_mem]
  exact ⟨fun ⟨b,bmem,eq⟩ => eq.symm.trans (congrArg e.j ((one_mem _ _ _).mp bmem)),
    fun eq => ⟨x,(one_mem _ _ _).mpr rfl,eq.symm⟩⟩

theorem native_measure_lift_zero (e : Inclusion M E) {k X μ : M.obj}
    {V : E.obj} (x : SupportStock M M.empty k X)
    (gm : μ = M.singleton (M.singleton M.empty))
    (em : V = E.singleton (E.singleton E.empty)) :
    ∀ D, E.mem D V ↔ E.sub D (e.j X) ∧ ∃ A, E.mem A (e.j μ) ∧ E.sub A D := by
  have x0 : X = M.singleton M.empty := by
    apply M.laws.ext
    intro t
    rw [x t,supportMap_iff,one_mem]
    constructor
    · intro m
      exact M.laws.ext _ _ (fun z => ⟨fun zt => by
        obtain ⟨i,in',_⟩ := m.1 _ zt
        exact (M.laws.empty_spec _ in').elim,fun ze => (M.laws.empty_spec _ ze).elim⟩)
    · rintro rfl
      exact ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
  subst μ
  subst V
  rw [x0,check_singleton,check_singleton,check_singleton,e.zero]
  intro D
  rw [one_mem]
  constructor
  · rintro rfl
    exact ⟨fun _ h => h,_,(one_mem _ _ _).mpr rfl,fun _ h => h⟩
  · rintro ⟨dX,A,a0,p⟩
    have a := (one_mem _ _ _).mp a0
    subst A
    exact E.laws.ext _ _ (fun t => ⟨dX _,p _⟩)

end IU13B1.Large
