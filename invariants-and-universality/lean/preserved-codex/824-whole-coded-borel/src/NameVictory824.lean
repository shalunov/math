import Pointwise824
import MixStrategy824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

/-- Refutation is a forcing assertion on a positive condition. Both the
strategy and the opposing play are names in the same quotient. -/
def refutable (Q V S T W E p d : M.obj) :=
  ∃ f, namesReal M Q T f ∧ ∃ (side : Bool) (q : M.obj), code M q ∧
    (∀ x r, real M x → real M r → (I M q x r ↔ defeat h W E p d x r (M.app f r) side)) ∧
    possible h Q V q S

include h
theorem refutation_iff (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) (cp : code M p) (cd : code M d)
    (w : works M W) (a : namesReal M Q T f) :
    refutable h Q V S T W E p d ↔ positive M (fun r => ¬ selectedOn h W E p d f r) := by
  rw [positive_failure h z w a.2.1]
  constructor
  · rintro ⟨g,c,s,q,cq,y,v⟩
    have e := (stable_selection h z wo t cq b c a
      (fun x r i => defeat h W E p d x r i s) y).mp v
    exact ⟨s,positive_of_selection h e⟩
  · rintro ⟨s,y⟩
    obtain ⟨i,ci⟩ := (codedMap_iff _).mp a.2.1
    obtain ⟨l,m⟩ := failure_code h cp ci cd w E s
    obtain ⟨q,cq,u⟩ := loss_code h m
    exact ⟨f,a,s,q,cq,u,(defeat_iff_name h z wo t b cq u).mp y⟩

theorem named_win_iff (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) (cp : code M p) (cd : code M d)
    (w : works M W) (a : namesReal M Q T f) :
    (¬ refutable h Q V S T W E p d) ↔ coinNull M (fun r => ¬ selectedOn h W E p d f r) := by
  rw [refutation_iff h z wo t b cp cd w a,positive]
  exact ⟨Classical.byContradiction,fun e n => n e⟩

theorem existence_iff (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) (cp : code M p) (cd : code M d)
    (w : works M W) :
    (∃ T, M.Map T M.omega Q ∧ ¬ refutable h Q V S T W E p d) ↔
    (∃ f, codedMap M f ∧ coinNull M (fun r => ¬ selectedOn h W E p d f r)) := by
  constructor
  · rintro ⟨T,m,v⟩
    obtain ⟨_,_,g,_,_,_,_,_,_,a,_⟩ := read_name h z wo t m
    exact ⟨g,a.2.1,(named_win_iff h z wo t b cp cd w a).mp v⟩
  · rintro ⟨g,m,v⟩
    obtain ⟨T,a⟩ := name_of_read h z wo t m
    exact ⟨T,a.1,(named_win_iff h z wo t b cp cd w a).mpr v⟩

theorem named_failure (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) (cp : code M p) (cd : code M d)
    (w : works M W) (a : namesReal M Q T f)
    (n : positive M (fun r => ¬ selectedOn h W E p d f r)) :
    ∃ (side : Bool) (q u g R : M.obj), code M q ∧
      (∀ x r, real M x → real M r → (I M q x r ↔ defeat h W E p d x r (M.app f r) side)) ∧
      condition M u ∧ codedMap M g ∧ namesReal M Q R g ∧
      (∀ r, real M r → event M u r → defeat h W E p d (M.app g r) r (M.app f r) side) ∧
      forcesTest h Q V q R S u := by
  obtain ⟨s,y⟩ := (positive_failure h z w a.2.1).mp n
  obtain ⟨i,ci⟩ := (codedMap_iff _).mp a.2.1
  obtain ⟨l,m⟩ := failure_code h cp ci cd w E s
  obtain ⟨q,cq,u⟩ := loss_code h m
  obtain ⟨v,g,R,k⟩ := positive_counterplay h z wo t b cq u y
  exact ⟨s,q,v,g,R,cq,u,k⟩
end Brief824.Degree
