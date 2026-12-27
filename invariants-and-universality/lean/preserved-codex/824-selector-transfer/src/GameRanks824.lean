import Counterplay824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable (j : Inner N M) {W E p q d f : N.obj} {F : M.obj}
def rankedSearch (W E p d f : N.obj) (F : M.obj) (side : Bool) :=
  ∃ g, real N g ∧
    ((∃ x, Tree.projection N g x) ↔ counter j.inside W E p d f side) ∧
    ((∃ x, Tree.projection M (j.i g) x) ↔
      counter j.outside (j.i W) (j.i E) (j.i p) (j.i d) F side) ∧
    certificate j (¬ counter j.inside W E p d f side) g

theorem project (cp : code N p) (rq : represented N q f) (cd : code N d)
    (w : works N W) (rf : represented M (j.i q) F) (E : N.obj) (side : Bool) :
    rankedSearch j W E p d f F side := by
  obtain ⟨D,t⟩ := scheme_exists j.inside cp rq.2.1 cd
  obtain ⟨g,rg,a,b,c⟩ := Layer.projection j D (row_in j.inside)
    (pins_in j.inside W E side true) (pins_in j.inside W E side false)
    (row_up j) (pins_up j W E side true) (pins_up j W E side false)
  have m := exact_search (E := E) j.inside side cp rq cd w t
  have n := exact_search (E := j.i E) j.outside side ((j.code_iff p).mpr cp) rf
    ((j.code_iff d).mpr cd) (upward j w) (scheme_up j cp rq.2.1 cd t)
  exact ⟨g,rg,a.trans m,b.trans n,fun fail => c (fun e => fail (m.mp e))⟩

theorem same_counter {side : Bool} (a : rankedSearch j W E p d f F side) :
    (¬ counter j.outside (j.i W) (j.i E) (j.i p) (j.i d) F side) ↔
    ¬ counter j.inside W E p d f side := by
  obtain ⟨g,rg,s,t,_⟩ := a
  exact (not_congr t.symm).trans ((((internal_transfer j).2.2.1 g rg).1).trans (not_congr s))

/-- The same real code reads the selector in both models. Both payoff and domain
are interpreted on all reals of the relevant model. Each possible losing side
has a separate search, with its own internal ordinal ranking when empty. -/
theorem selector_transfer (cp : code N p) (cq : code N q) (cd : code N d) :
    ∃ W E f F, works N W ∧ works M (j.i W) ∧ turns N E ∧ turns M (j.i E) ∧
      represented N q f ∧ represented M (j.i q) F ∧
      Word.allBasic j.inside f ∧ Word.allBasic j.outside F ∧
      (∀ r, real N r → M.app F (j.i r) = j.i (N.app f r)) ∧
      (∀ side, rankedSearch j W E p d f F side) ∧
      (validOn j.outside (j.i W) (j.i E) (j.i p) (j.i d) F ↔ validOn j.inside W E p d f) := by
  obtain ⟨F,rf⟩ := j.outside.read_function ((j.code_iff _).mpr cq)
  obtain ⟨f,rq,agree⟩ := j.restrict_read rf
  obtain ⟨W,w⟩ := Approx.dictionary j.inside
  obtain ⟨E,e⟩ := evens j.inside
  have a := project j cp rq cd w rf E
  refine ⟨W,E,f,F,w,upward j w,e,turns_up j e,rq,rf,
    (Word.allBasic_iff ..).mpr ((codedMap_iff ..).mpr ⟨_,rq⟩),
    (Word.allBasic_iff ..).mpr ((codedMap_iff ..).mpr ⟨_,rf⟩),agree,a,?_⟩
  rw [no_counter,no_counter]
  exact forall_congr' (fun side => same_counter j (a side))
end Brief824.Game
