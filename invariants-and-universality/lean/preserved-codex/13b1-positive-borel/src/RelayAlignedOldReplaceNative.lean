import RelayAlignedFactorNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

/-- Replacement in an included predicate can use the relation constructed
in the original rank. Every coordinate compared by the new test is read
from one of the two original graphs. -/
theorem actual_aligned_old_replace {V M : ZFCModel.{0}} {δ W A n C : V.obj} {P i : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (ax : V.mem A (V.app W δ)) (nw : V.mem n V.omega) (cc : codes V n A C)
    (hp : M.mem P (e.j (V.power C))) (ni : M.mem i (e.j n)) :
    ∃ B, M.mem B (e.j (V.app W δ)) ∧
      M.Rel (e.j C) (e.j A) B (ReplaceRead M (e.j n) P i) := by
  obtain ⟨D,_,rfl⟩ := (e.members _ _).mp hp
  obtain ⟨j,_,rfl⟩ := (e.members _ _).mp ni
  obtain ⟨B,br⟩ := actual_replace_relation V C A n D j
  have nx := v.trans h.1.1 (at_top _ _) _ (rank_omega_mem h v) _ nw
  obtain ⟨U,up⟩ := V.cartesian n A
  have cx : V.mem C (V.app W δ) :=
    rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nx ax up))
      (fun f fc => (V.laws.power_spec _ _).mpr
        (fun z zf => (up _).mpr ((LevyGraph.of_map ((cc _).mp fc)).1 _ zf)))
  obtain ⟨Z,zp⟩ := V.cartesian C A
  have bx : V.mem B (V.app W δ) := rank_subset_mem v (limit_rank_product_object h v cx ax zp)
    (fun t tb => (zp _).mpr (br.1 _ tb))
  refine ⟨e.j B,(e.mem _ _).mpr bx,?_,?_⟩
  · intro t tb
    obtain ⟨w,wb,rfl⟩ := (e.members _ _).mp tb
    obtain ⟨s,a,sc,aa,rfl⟩ := br.1 _ wb
    exact ⟨_,_,(e.mem _ _).mpr sc,(e.mem _ _).mpr aa,e.ordered _ _⟩
  · intro s a sc aa
    obtain ⟨u,uc,rfl⟩ := (e.members _ _).mp sc
    obtain ⟨b,ba,rfl⟩ := (e.members _ _).mp aa
    refine (e.graph _ _ _).trans ((br.2 _ _ uc ba).trans ?_)
    constructor
    · rintro ⟨t,td,tb,rest⟩
      refine ⟨_,(e.mem _ _).mpr td,(e.graph _ _ _).mpr tb,?_⟩
      intro k x y kn ne kx ky
      obtain ⟨l,r,rfl,rfl,lr⟩ := actual_inclusion_graph_entry e kx
      obtain ⟨m,q,eq,rfl,mq⟩ := actual_inclusion_graph_entry e ky
      obtain rfl := e.inj _ _ eq
      exact congrArg e.j (rest _ _ _ ((e.mem _ _).mp kn) (fun z => ne (congrArg e.j z)) lr mq)
    · rintro ⟨t,td,tb,rest⟩
      obtain ⟨w,wd,rfl⟩ := (e.members _ _).mp td
      refine ⟨w,wd,(e.graph _ _ _).mp tb,?_⟩
      intro k x y kn ne kx ky
      exact e.inj _ _ (rest _ _ _ ((e.mem _ _).mpr kn) (fun z => ne (e.inj _ _ z))
        ((e.graph _ _ _).mpr kx) ((e.graph _ _ _).mpr ky))

end IU13B2.Dyadic.InternalTree.Loom.RankSets
