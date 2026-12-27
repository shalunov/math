import BooleanEvaluation824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {C Q V T S p q L f g : M.obj}
def randomName (M : Sets.{u}) (Q S : M.obj) :=
  ∃ g, namesReal M Q S g ∧ ∀ x, real M x → M.app g x = x

noncomputable def rootOutput := pair h (two h) (zero h)

def forcesTest (Q V p T S q : M.obj) :=
  ∃ L, booleanGraph h Q p T S L ∧
    belowClass M (M.app V q) (M.app L (rootOutput h).val)
include h

theorem random_name (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E) (t : classes M C Q V) :
    ∃ R, randomName M Q R := by
  obtain ⟨p,b,e⟩ := export_code h (left_code h)
  obtain ⟨u,m⟩ := h.read_function b
  obtain ⟨R,n⟩ := name_of_read h z d t ((codedMap_iff _).mpr ⟨p,m⟩)
  refine ⟨R,u,n,?_⟩
  intro x rx
  refine h.bit_ext (ZF.real_image m rx) rx ?_
  intro i ni
  exact (m.2.2 _ _ rx ni).trans (e ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩)

theorem forcing_iff (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (cp : code M p)
    (a : namesReal M Q T f) (b : namesReal M Q S g) (cq : code M q) :
    forcesTest h Q V p T S q ↔ aeLe M (event M q) (fun x => I M p (M.app f x) (M.app g x)) := by
  obtain ⟨R,u,e,v⟩ := boolean_evaluation h z d t cp a.1 b.1
  obtain ⟨A,l,n,_⟩ := v f g a b
  let i := rootOutput h
  have eq (x) (rx : real M x) :
      event M (M.app A i.val) x ↔ I M p (M.app f x) (M.app g x) := by
    obtain ⟨U,r,m⟩ := l.2 x rx
    exact (m _ i.property).trans (emitted h cp (Word.image a.2.1.1 rx) (Word.image b.2.1.1 rx)
      r (zero h)).symm
  have k := ae_of_iff h eq
  constructor
  · rintro ⟨G,m,w⟩
    rw [e _ m,n i.val i.property,quotient_le h z t cq (l.1.2 _ i.property)] at w
    exact ae_trans h z w k.1
  · intro s
    refine ⟨R,u,?_⟩
    rw [n i.val i.property,quotient_le h z t cq (l.1.2 _ i.property)]
    exact ae_trans h z s k.2

theorem random_test (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (cp : code M p)
    (a : namesReal M Q T f) (b : randomName M Q S) (cq : code M q) :
    forcesTest h Q V p T S q ↔ aeLe M (event M q) (fun x => I M p (M.app f x) x) := by
  obtain ⟨u,r,e⟩ := b
  rw [forcing_iff h z d t cp a r cq]
  have y := ae_of_iff h (P := fun x => I M p (M.app f x) (M.app u x))
    (Q := fun x => I M p (M.app f x) x) (fun x rx => by rw [e _ rx])
  exact ⟨fun l => ae_trans h z l y.1,fun l => ae_trans h z l y.2⟩
end Brief824.Degree
