import Sections824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {F G : Family M} {L R : Lists M} {P Q : Wire M} {c : Context M}
theorem lift_conj (v : valid L) {U : c.B.obj} (e : reads (substLists h L P Q) c U) :
    ∃ T, reads L c T ∧ ∀ i,
      (output (substLists h L P Q) (valAt c U) i ↔ requiresAt P Q (output L (valAt c T)) i) := by
  obtain ⟨T,t,o⟩ := partition h c U (zero h)
  obtain ⟨a,b,_,_,u,_⟩ := numbers h
  have s : reads L c T := by
    refine ⟨t,?_⟩
    rw [o]
    intro i
    dsimp only
    rw [e.2]
    simp only [substLists,any_union,any_row,any_tile,a,b,false_and,true_and,or_false]
  have one' := fun i => e.2 (pair h (one h) i)
  have two' := fun i => e.2 (pair h (two h) i)
  simp only [substLists,any_union,any_row,any_tile,Ne.symm a,Ne.symm b,u,Ne.symm u,
    false_and,true_and,or_false,false_or,any_eq,any_comp] at one' two'
  have neg' : any L.out (fun j => ¬valAt c T j) = fun i => ¬output L (valAt c T) i := by
    funext i
    apply propext
    obtain ⟨k,m,n⟩ := v.2 i
    constructor
    · rintro ⟨j,p,d⟩ ⟨l,q,f⟩
      rw [n j p] at d
      rw [n l q] at f
      exact d f
    · exact fun b => ⟨k,m,fun y => b ⟨k,m,y⟩⟩
  refine ⟨T,s,?_⟩
  intro i
  change (∃ k, k = pair h (two h) i ∧ valAt c U k) ↔ _
  simp only [exists_eq_left,two',one']
  rw [o] at neg'
  rw [o,neg']
  constructor
  · intro n
    exact ⟨fun k p => Classical.byContradiction fun t => n (.inr ⟨k,p,t⟩),
      fun k q t => n (.inl ⟨k,q,t⟩)⟩
  · rintro ⟨p,q⟩ (⟨k,a,t⟩|⟨k,a,t⟩)
    · exact q k a t
    · exact t (p k a)

include h in
theorem requirements (a : coded F) (r : RelIn M P) (t : RelIn M Q) :
    coded (fun c i => requiresAt P Q (F c) i) := by
  obtain ⟨L,s,v,g⟩ := a
  refine ⟨_,stored_subst h _ _ _ s r t,subst_wf h _ _ _ v,?_⟩
  intro c U m i
  obtain ⟨T,e,f⟩ := lift_conj h v m
  rw [f,show output L (valAt c T) = F c from read_any g e]

include h
theorem complement (a : coded F) : coded (fun c i => ¬F c i) := by
  refine recode (requirements h a (Game.blank_in h) (diag h)) ?_
  intro c i
  simp [requiresAt,Game.blank]

theorem some_of (a : coded F) (r : RelIn M P) : coded (fun c => any P (F c)) := by
  refine recode (complement h (requirements h a (Game.blank_in h) r)) ?_
  intro c i
  simp [any,requiresAt,Game.blank]

theorem every (a : coded F) (r : RelIn M P) : coded (fun c i => ∀ k, P i k → F c k) := by
  refine recode (requirements h a r (Game.blank_in h)) ?_
  intro c i
  simp [requiresAt,Game.blank]
end Brief824.Degree
