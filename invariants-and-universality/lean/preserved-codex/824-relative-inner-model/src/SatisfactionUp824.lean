import SyntaxUp824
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

variable {p X Y s c C T : N.obj}
theorem literal_up (p s k a b : N.obj) :
    literal M (j.i p) (j.i s) (j.i k) (j.i a) (j.i b) ↔ literal N p s k a b := by
  constructor
  · rintro ⟨x,y,u,v,t⟩
    obtain ⟨x,r,rfl⟩ := j.unpair u
    obtain ⟨y,w,rfl⟩ := j.unpair v
    simp only [← number_up j,j.eq_iff,j.mem] at t
    exact ⟨_,_,r,w,t⟩
  · rintro ⟨x,y,u,v,t⟩
    refine ⟨_,_,(j.at_pair ..).mpr u,(j.at_pair ..).mpr v,?_⟩
    simpa only [← number_up j,j.eq_iff,j.mem] using t

theorem rule_up (X p T s k a b : N.obj) :
    rule M (j.i X) (j.i p) (j.i T) (j.i s) (j.i k) (j.i a) (j.i b) ↔
      rule N X p T s k a b := by
  simp only [rule,literal_up j,← number_up j,j.eq_iff,j.at_pair]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · exact fun g x m t y => (j.at_pair ..).mp (g _ ((j.mem ..).mpr m) _ (cons_up j y))
  · intro g x m t y
    obtain ⟨x,u,rfl⟩ := j.unpack m
    obtain ⟨t,e,rfl⟩ := cons_back j y
    exact (j.at_pair ..).mpr (g _ u _ e)

theorem table_up (g : syntaxTree N C) (q : table N X p C N.omega T) :
    table M (j.i X) (j.i p) (j.i C) M.omega (j.i T) := by
  rintro _ ⟨n,m,l⟩ s u
  obtain ⟨i,ni,rfl⟩ := j.nat_back m
  obtain ⟨t,y,rfl⟩ := j.unpair l
  obtain ⟨s,w,rfl⟩ := env_back j u
  obtain ⟨_,k,a,b,rfl,_⟩ := g _ _ y
  rw [j.at_pair,q _ ⟨_,ni,y⟩ _ w,node_up,node_test j.outside,node_test j.inside,rule_up]

theorem absolute_truth (g : expression N c) (u : env N X s) (p : N.obj) :
    trueAt M (j.i X) (j.i p) (j.i c) (j.i s) ↔ trueAt N X p c s := by
  obtain ⟨B,t,i,m,v⟩ := g
  obtain ⟨W,e⟩ := truth_exists j.inside t X p
  rw [truth_iff j.inside t ⟨i,m,v⟩ e u,
    truth_iff j.outside (tree_up j t) ⟨_,(j.nat_iff ..).mpr m,(j.at_pair ..).mpr v⟩
      (table_up j t e) (env_up j u),j.at_pair]

theorem defines_up (g : expression N c) (v : defines N p X c s Y) :
    defines M (j.i p) (j.i X) (j.i c) (j.i s) (j.i Y) := by
  intro x
  constructor
  · intro m
    obtain ⟨x,k,rfl⟩ := j.unpack m
    obtain ⟨b,z⟩ := (v x).mp k
    refine ⟨(j.mem ..).mpr b,?_⟩
    intro t y
    obtain ⟨t,l,rfl⟩ := cons_back j y
    exact (absolute_truth j g l.1 p).mpr (z t l)
  · rintro ⟨m,f⟩
    obtain ⟨x,k,rfl⟩ := j.unpack m
    exact (j.mem ..).mpr ((v _).mpr ⟨k,fun t y =>
      (absolute_truth j g y.1 p).mp (f _ (cons_up j y))⟩)

theorem produced_up (u : produced N p X Y) : produced M (j.i p) (j.i X) (j.i Y) := by
  obtain ⟨c,s,g,v,e⟩ := u
  exact ⟨_,_,expr_up j g,env_up j v,defines_up j g e⟩

theorem produced_back {Z : M.obj} (e : produced M (j.i p) (j.i X) Z) :
    ∃ Y, produced N p X Y ∧ j.i Y = Z := by
  obtain ⟨c,s,g,v,u⟩ := e
  obtain ⟨c,t,rfl⟩ := term_back j g
  obtain ⟨s,r,rfl⟩ := env_back j v
  obtain ⟨Y,y⟩ := extension j.inside p X c s
  exact ⟨_,⟨_,_,t,r,y⟩,j.outside.ext _ _ fun x => (defines_up j t y x).trans (u x).symm⟩

theorem defP_absolute (e : defP N p X Y) : defP M (j.i p) (j.i X) (j.i Y) := by
  intro x
  constructor
  · intro m
    obtain ⟨t,u,rfl⟩ := j.unpack m
    exact produced_up j ((e _).mp u)
  · intro z
    obtain ⟨t,u,rfl⟩ := produced_back j z
    exact (j.mem ..).mpr ((e _).mpr u)
end Brief824.Relative
