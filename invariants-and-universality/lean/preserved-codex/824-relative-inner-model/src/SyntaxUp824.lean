import CatalogLift824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)
universe v
variable {N : Sets.{v}} (j : Inner N M)

variable {p X s C : N.obj}
theorem catalog_up (q : catalog N C) : catalog M (j.i C) := by
  refine ⟨tree_up j q.1,?_⟩
  intro n k a b nn g
  obtain ⟨n,ni,rfl⟩ := j.nat_back nn
  have z : ∀ t, below M (j.i C) (j.i n) t → ∃ u, j.i u = t := by
    rintro _ ⟨_,_,e⟩
    obtain ⟨_,u,_,_,rfl⟩ := both_back j e
    exact ⟨u,rfl⟩
  obtain ⟨l,u,v,rfl,rfl,rfl⟩ : ∃ l u v, j.i l = k ∧ j.i u = a ∧ j.i v = b := by
    rcases g with ⟨e,t,w⟩|⟨rfl,t,w⟩|⟨rfl,t,rfl⟩
    · obtain ⟨u,_,rfl⟩ := j.nat_back t
      obtain ⟨v,_,rfl⟩ := j.nat_back w
      rcases e with rfl|rfl|rfl
      · exact ⟨_,u,v,number_up j 0,rfl,rfl⟩
      · exact ⟨_,u,v,number_up j 1,rfl,rfl⟩
      · exact ⟨_,u,v,number_up j 2,rfl,rfl⟩
    · obtain ⟨u,rfl⟩ := z _ t
      obtain ⟨v,rfl⟩ := z _ w
      exact ⟨_,u,v,number_up j 3,rfl,rfl⟩
    · obtain ⟨u,rfl⟩ := z _ t
      exact ⟨_,u,u,number_up j 4,rfl,rfl⟩
  rw [← node_up,j.at_pair]
  exact q.2 _ _ _ _ ni ((legal_up j ..).mp g)

theorem term_back {c : M.obj} (e : expression M c) :
    ∃ t, expression N t ∧ j.i t = c := by
  obtain ⟨D,u,n,m,y⟩ := e
  obtain ⟨B,v⟩ := catalog_exists j.inside
  have r := captured j.outside (catalog_up j v) u n c y
  obtain ⟨i,ni,rfl⟩ := j.nat_back m
  obtain ⟨t,g,rfl⟩ := j.unpair r
  exact ⟨t,⟨B,v.1,i,ni,g⟩,rfl⟩

theorem expr_up {c : N.obj} (e : expression N c) : expression M (j.i c) := by
  obtain ⟨B,v,n,m,u⟩ := e
  exact ⟨_,tree_up j v,_,(j.nat_iff _).mpr m,(j.at_pair ..).mpr u⟩

theorem env_up (e : env N X s) : env M (j.i X) (j.i s) := by
  obtain ⟨n,m,v⟩ := e
  exact ⟨_,(j.nat_iff _).mpr m,(j.map_iff ..).mpr v⟩

theorem env_back {t : M.obj} (v : env M (j.i X) t) :
    ∃ u, env N X u ∧ j.i u = t := by
  obtain ⟨n,m,g⟩ := v
  obtain ⟨i,a,rfl⟩ := j.nat_back m
  obtain ⟨u,rfl⟩ := j.finite_graph m g
  exact ⟨_,⟨_,a,(j.map_iff ..).mp g⟩,rfl⟩

theorem cons_up {x t : N.obj} (e : cons N X s x t) :
    cons M (j.i X) (j.i s) (j.i x) (j.i t) := by
  refine ⟨env_up j e.1,j.empty ▸ (j.at_pair ..).mpr e.2.1,?_⟩
  intro i m y
  obtain ⟨n,v,rfl⟩ := j.nat_back m
  rw [← j.succ]
  constructor
  · intro g
    obtain ⟨u,t,rfl⟩ := j.unpair g
    exact (j.at_pair ..).mpr ((e.2.2 n v u).mp t)
  · intro g
    obtain ⟨u,t,rfl⟩ := j.unpair g
    exact (j.at_pair ..).mpr ((e.2.2 n v u).mpr t)

theorem cons_back {x : N.obj} {u : M.obj} (e : cons M (j.i X) (j.i s) (j.i x) u) :
    ∃ t, cons N X s x t ∧ j.i t = u := by
  obtain ⟨t,y,rfl⟩ := env_back j e.1
  refine ⟨t,⟨y,?_,?_⟩,rfl⟩
  · rw [← j.at_pair,j.empty]
    exact e.2.1
  · intro n m r
    rw [← j.at_pair,← j.at_pair,j.succ]
    exact e.2.2 _ ((j.nat_iff ..).mpr m) _
end Brief824.Relative
