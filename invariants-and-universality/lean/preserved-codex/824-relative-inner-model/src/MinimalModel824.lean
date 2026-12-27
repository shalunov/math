import StageRelation824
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

def sharesOrdinals (j : Inner N M) :=
  ∀ a, M.Ordinal a → ∃ i, N.Ordinal i ∧ j.i i = a

theorem relation_up {p X T : N.obj} (d : stageRelation N p X T) :
    stageRelation M (j.i p) (j.i X) (j.i T) := by
  intro t
  constructor
  · intro m
    obtain ⟨t,b,rfl⟩ := j.unpack m
    obtain ⟨c,s,rfl,g,w,u⟩ := (d t).mp b
    exact ⟨_,_,j.ordered c s,expr_up j g,env_up j w,(absolute_truth j g w p).mpr u⟩
  · rintro ⟨c,s,rfl,g,w,u⟩
    obtain ⟨c,y,rfl⟩ := term_back j g
    obtain ⟨s,v,rfl⟩ := env_back j w
    rw [← j.ordered,j.mem]
    exact (d _).mpr ⟨_,_,rfl,y,v,(absolute_truth j y v p).mp u⟩

theorem absolute_class (z : sharesOrdinals j) (p : N.obj) (t : M.obj) :
    inside M (j.i p) t ↔ ∃ x, inside N p x ∧ j.i x = t := by
  constructor
  · rintro ⟨a,X,o,l,m⟩
    obtain ⟨i,r,rfl⟩ := z a o
    obtain ⟨Y,e⟩ := level_exists j.inside p i r
    obtain rfl := level_unique j.outside _ _ o _ _ (level_up j e) l
    obtain ⟨x,v,rfl⟩ := j.unpack m
    exact ⟨_,⟨_,_,r,e,v⟩,rfl⟩
  · rintro ⟨x,⟨i,Y,o,e,v⟩,rfl⟩
    exact ⟨_,_,j.ordinal o,level_up j e,(j.mem ..).mpr v⟩

theorem minimal (z : sharesOrdinals j) (p : N.obj) :
    ∃ k : Inner (model j.outside (j.i p)) N,
      (∀ x, j.i (k.i x) = (embedding j.outside (j.i p)).i x) ∧
      (∀ y, (∃ x, k.i x = y) ↔ inside N p y) := by
  let e := embedding j.outside (j.i p)
  have t := fun x => (absolute_class j z p (e.i x)).mp (belongs j.outside (j.i p) x)
  let f := fun x => Classical.choose (t x)
  have q : ∀ x, inside N p (f x) ∧ j.i (f x) = e.i x := fun x => Classical.choose_spec (t x)
  have onto : ∀ y, (∃ x, f x = y) ↔ inside N p y := by
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact (q x).1
    · intro m
      have a := (absolute_class j z p (j.i y)).mpr ⟨y,m,rfl⟩
      obtain ⟨x,u⟩ := intro_obj j.outside (j.i p) a
      exact ⟨x,j.inj ((q x).2.trans u)⟩
  refine ⟨⟨e.inside,j.inside,f,?_,?_⟩,fun x => (q x).2,onto⟩
  · intro x y
    rw [← j.mem,(q x).2,(q y).2]
    exact e.mem x y
  · intro y t m
    exact (onto t).mpr (member_closed j.inside (q y).1 m)

include h in
theorem unique_graph {p a G : M.obj} (v : graph M p a G) :
    ∀ T, graph M p a T → T = G := by
  intro T t
  exact h.ext _ _ fun x => (t x).trans (v x).symm
end Brief824.Relative
