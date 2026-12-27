import BooleanLoss824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Game Relative
variable {N : Sets.{u}} (j : Inner M N)
variable {C Q V R T p d : M.obj}
def candidates (Q V R p : M.obj) :=
  ∀ T d, M.Map T M.omega Q → code M d →
  ∃ A B q f F W E,
    events M A ∧ events M B ∧ code M q ∧ reads_bits M A q ∧
    namesReal M Q T f ∧ decides M V T A B f ∧
    represented M q f ∧ represented N (j.i q) F ∧
    Word.allBasic j.inside f ∧ Word.allBasic j.outside F ∧
    (∀ r k, real N r → nat N k →
      (digit N F k r ↔ event N (N.app (j.i A) k) r)) ∧
    (∀ r, real M r → N.app F (j.i r) = j.i (M.app f r)) ∧
    works M W ∧ works N (j.i W) ∧ turns M E ∧ turns N (j.i E) ∧
    (∀ side, counterValues j.inside Q V R T W E p d f side ∧
      rankedSearch j W E p d f F side ∧
      ((¬counter j.outside (j.i W) (j.i E) (j.i p) (j.i d) F side) ↔
        ¬counter j.inside W E p d f side)) ∧
    (positive M (fun r => ¬selectedOn j.inside W E p d f r) ↔
      ∃ side, positive M (lossSet j.inside W E p d f side)) ∧
    (chooses j.outside (j.i W) (j.i E) (j.i p) (j.i d) F ↔ chooses j.inside W E p d f)

theorem candidate_names (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q R) (cp : code M p) :
    candidates j Q V R p := by
  intro T d m cd
  obtain ⟨A,B,q,f,v,u,cq,e,r,_,a,y⟩ := bit_names j.inside z wo t m
  obtain ⟨W,E,g,F,w,w',s,s',i,l,o,o',k,_,t',b'⟩ := coded_selector_transfer j cp cq cd
  obtain rfl := j.inside.unique_read r i
  refine ⟨A,B,q,f,F,W,E,v,u,cq,e,a,y,r,l,o,o',fun _ _ rx nk => read_bits j e l rx nk,k,w,w',s,s',?_,
    positive_failure j.inside z w a.2.1,b'⟩
  intro side
  obtain ⟨⟨_,test⟩,_,p',e'⟩ := t' side
  exact ⟨counter_values j.inside z wo t b a test,p',e'⟩

def randomCalculus (Q V R : M.obj) :=
  randomName M Q R ∧
  (∀ T, M.Map T M.omega Q →
    ∃ A p, events M A ∧ (∀ i, nat M i → M.app V (M.app A i) = M.app T i) ∧
      code M p ∧ (∀ x, real M x → (event M p x ↔ ∃ i, nat M i ∧ event M (M.app A i) x)) ∧
      lub M Q T (M.app V p)) ∧
  (∀ f, codedMap M f → ∃ T, namesReal M Q T f) ∧
  (∀ T f g, namesReal M Q T f → namesReal M Q T g → coinNull M (fun x => M.app f x ≠ M.app g x)) ∧
  ∀ p, code M p → ∀ T S, M.Map T M.omega Q → M.Map S M.omega Q →
    ∃ G, booleanGraph h Q p T S G ∧ (∀ H, booleanGraph h Q p T S H → H = G) ∧
    ∀ f g, namesReal M Q T f → namesReal M Q S g →
      ∃ A, nodeEvents M p f g A ∧ (∀ i, nat M i → M.app G i = M.app V (M.app A i)) ∧
        ∀ k : O M, interpretation M (fun x => eval M p (M.app f x) (M.app g x) k.val)
          (M.app G (pair h (two h) k).val)

theorem calculus (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q R) : randomCalculus h Q V R :=
  ⟨b,fun _ => countable_sup h z wo t,fun _ => name_of_read h z wo t,
    fun _ _ _ => simultaneous_agreement h z wo t, fun _ c _ _ => boolean_evaluation h z wo t c⟩
end Brief824.Degree
