import NodeChildren824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def apart (M : Sets.{u}) (U W : M.obj) :=
  ∀ p q, M.mem p U → M.mem q W → coinNull M (fun x => event M p x ∧ event M q x)
def booleanGraph (Q p T S L : M.obj) :=
  M.Map L M.omega Q ∧
  (∀ k : O M, M.app L (pair h (zero h) k).val = M.app T k.val ∧
    M.app L (pair h (one h) k).val = M.app S k.val) ∧
  ∀ b k i, idx M b k i → ¬ M.mem b M.two →
    ∀ U, M.mem U Q → (belowClass M U (M.app L i) ↔ ∀ j, nat M j → edge M p i j → apart M U (M.app L j))

variable {C Q V p q A : M.obj}
include h

theorem apart_ok (z : choice M) (t : classes M C Q V) (a : code M p) (b : code M q) :
    apart M (M.app V p) (M.app V q) ↔ coinNull M (fun x => event M p x ∧ event M q x) := by
  have e := t.2.2.1 p a
  have g := t.2.2.1 q b
  constructor
  · exact fun d => d p q (self_class h a e) (self_class h b g)
  · intro d s r u w
    refine null_sub (null_union h z d (null_union h z ((e _).mp u).2.2 ((g _).mp w).2.2)) ?_
    intro x _ l
    by_cases k : event M p x
    · by_cases j : event M q x
      · exact .inl ⟨k,j⟩
      · exact .inr (.inr ⟨l.2,j⟩)
    · exact .inr (.inl ⟨l.1,k⟩)

theorem class_ext (z : choice M) (t : classes M C Q V) {X Y : M.obj}
    (a : M.mem X Q) (b : M.mem Y Q)
    (r : ∀ U, M.mem U Q → (belowClass M U X ↔ belowClass M U Y)) : X = Y := by
  obtain ⟨p',v,g⟩ := (t.2.2.2 _).mp a
  obtain ⟨q',u,e⟩ := (t.2.2.2 _).mp b
  have l := value_unique h g (t.2.2.1 _ v)
  have n := value_unique h e (t.2.2.1 _ u)
  subst X Y
  rw [quotient_eq h z t v u]
  exact ⟨(quotient_le h z t v u).mp ((r _ a).mp ((quotient_le h z t v v).mpr
      (ae_of h fun _ _ => id))),
    (quotient_le h z t u v).mp ((r _ b).mpr ((quotient_le h z t u u).mpr (ae_of h fun _ _ => id)))⟩

theorem class_sequence (t : classes M C Q V) (e : events M A) :
    ∃ L, M.Map L M.omega Q ∧ ∀ i, nat M i → M.app L i = M.app V (M.app A i) := by
  obtain ⟨⟨_,m⟩,a⟩ := e
  obtain ⟨T,v,q⟩ := h.tabulate (D := M.omega) (Y := Q) (fun i y => M.app V (M.app A i) = y)
    (someQ (both (cell 4 3 0) (cell 5 0 1))) (push A fun _ => V)
    (by
      intro i ni y _
      simp only [some_ok,both_ok,cell_ok _ h,push,h.cell_app m ni,exists_eq_left']
      exact h.cell_app t.2.1 ((t.1 _).mpr (a _ ni)) y)
    (fun _ ni => ⟨_,(t.2.1.2 _ ((t.1 _).mpr (a _ ni))).1,rfl,fun _ b => b.symm⟩)
  exact ⟨T,v,fun i ni => (q i ni).symm⟩

theorem boolean_rows (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (cp : code M p) {T S f g : M.obj}
    (a : namesReal M Q T f) (b : namesReal M Q S g) (u : nodeEvents M p f g A) :
    ∃ L, booleanGraph h Q p T S L ∧ ∀ i, nat M i → M.app L i = M.app V (M.app A i) := by
  obtain ⟨L,m,o⟩ := class_sequence h t u.1
  refine ⟨L,⟨m,?_,?_⟩,o⟩
  · intro k
    have e (x) (rx : real M x) :
        (digit M f k.val x ↔ event M (M.app A (pair h (zero h) k).val) x) ∧
        (digit M g k.val x ↔ event M (M.app A (pair h (one h) k).val) x) := by
      obtain ⟨_,r,l⟩ := u.2 x rx
      have j := leaves h r k
      exact ⟨(j.1.symm.trans (l _ (pair h (zero h) k).property).symm),
        j.2.symm.trans (l _ (pair h (one h) k).property).symm⟩
    rw [o _ (pair h (zero h) k).property,o _ (pair h (one h) k).property]
    constructor
    · exact (class_member h z t (a.1.2 _ k.property).1 ((a.2.2 _ k.property _).mpr
        ⟨u.1.2 _ (pair h (zero h) k).property,ae_of_iff h fun _ rx => (e _ rx).1⟩)).2
    · exact (class_member h z t (b.1.2 _ k.property).1 ((b.2.2 _ k.property _).mpr
        ⟨u.1.2 _ (pair h (one h) k).property,ae_of_iff h fun _ rx => (e _ rx).2⟩)).2
  · intro x k i v y U l
    obtain ⟨r,c,e⟩ := (t.2.2.2 _).mp l
    rw [value_unique h e (t.2.2.1 _ c),o _ v.2.2.1,quotient_le h z t c (u.1.2 _ v.2.2.1),
      boolean_nor h z d cp u v y c]
    refine forall_congr' fun j => imp_congr_right fun nj => imp_congr_right fun _ => ?_
    rw [o _ nj,apart_ok h z t c (u.1.2 _ nj)]
end Brief824.Degree
