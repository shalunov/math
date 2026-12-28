import IU13BNativeMSLiftSupport
import IU13BNativeMSAllUltra
import IU13BWordUpMaps

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M E : ZFCModel.{0}}

private theorem old_subset_transport (e : Inclusion M E) {A B : M.obj}
    (h : M.sub A B) : E.sub (e.j A) (e.j B) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hx
  exact (e.mem _ _).mpr (h _ ha)

/-- The native successor Fubini test on an old positive set transports
using its actual old first-coordinate set and its exact old family of
second-coordinate large-set witnesses. -/
theorem native_old_finite_power_successor_positive (e : Inclusion M E)
    {n U μ X ν : M.obj} {U' μ' ν' : E.obj}
    (h : FiniteSuccSpec M n U μ X ν)
    (h' : FiniteSuccSpec E (e.j n) U' μ' (e.j X) ν')
    (base : ∀ B, M.mem B U → E.mem (e.j B) U')
    (prev : ∀ A, M.mem A μ → E.mem (e.j A) μ') :
    ∀ D, M.mem D ν → E.mem (e.j D) ν' := by
  intro D hD
  obtain ⟨sub,A,hA,a⟩ := (h D).mp hD
  refine (h' _).mpr ⟨old_subset_transport e sub,e.j A,prev _ hA,?_⟩
  intro x hx
  obtain ⟨x',hx',rfl⟩ := (e.members _ _).mp hx
  obtain ⟨B,hB,b⟩ := a _ hx'
  refine ⟨e.j B,base _ hB,?_⟩
  intro y hy
  obtain ⟨y',hy',rfl⟩ := (e.members _ _).mp hy
  obtain ⟨t,td,pre,tail⟩ := b _ hy'
  exact ⟨e.j t,(e.mem _ _).mpr td,old_subset_transport e pre,(e.graph _ _ _).mpr tail⟩

/-- A lifted measure and the receiving Fubini recursion are equal once
they share the exact check-image support: the old positive sets enter
the latter, and decision plus genuine completeness excludes any extra
sets in the latter. -/
theorem native_lifted_finite_power_successor_equal (e : Inclusion M E)
    {n U μ X ν : M.obj} {κ U' μ' ν' lifted : E.obj}
    (h : FiniteSuccSpec M n U μ X ν)
    (h' : FiniteSuccSpec E (e.j n) U' μ' (e.j X) ν')
    (base : ∀ B, M.mem B U → E.mem (e.j B) U')
    (prev : ∀ A, M.mem A μ → E.mem (e.j A) μ')
    (lift : ∀ S, E.mem S lifted ↔ E.sub S (e.j X) ∧
      ∃ D, M.mem D ν ∧ E.sub (e.j D) S)
    (dec : PowerDecision E (e.j X) lifted)
    (fil : PowerFilter E (e.j X) ν')
    (com : CompleteOn E κ ν') (ok : E.Ordinal κ) (wκ : E.mem E.omega κ) :
    lifted = ν' := by
  have old := native_old_finite_power_successor_positive e h h' base prev
  have into (S : E.obj) (s : E.mem S lifted) : E.mem S ν' := by
    obtain ⟨sx,D,d,sub⟩ := (lift S).mp s
    exact fil.2.2 _ _ (old D d) sub sx
  apply E.laws.ext
  intro S
  refine ⟨into S,fun s => ?_⟩
  rcases dec S ((h' S).mp s).1 with sl|⟨T,tl,away⟩
  · exact sl
  obtain ⟨Q,ql,qs,qt⟩ := power_measure_inter ok wκ com s (into T tl)
  obtain ⟨x,xq⟩ := fil.2.1 _ ql
  exact (away x (qt _ xq) (qs _ xq)).elim

end IU13B1.Large
