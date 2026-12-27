import CoinRoots824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {C Q V T A p f g : M.obj}
def digit (M : Sets.{u}) (f i x : M.obj) := M.app (M.app f x) i = M.one
def namesReal (M : Sets.{u}) (Q T f : M.obj) :=
  M.Map T M.omega Q ∧ codedMap M f ∧
    ∀ i, nat M i → interpretation M (digit M f i) (M.app T i)
include h

theorem interpretation_of {P : M.obj → Prop} {U : M.obj} (z : choice M)
    (m : value M p U) (e : ∀ x, real M x → (P x ↔ event M p x)) :
    interpretation M P U := by
  intro q
  rw [m]
  have r := ae_of_iff h e
  exact and_congr Iff.rfl ⟨ae_eq_trans h z r,ae_eq_trans h z ⟨r.2,r.1⟩⟩

theorem read_name (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (m : M.Map T M.omega Q) :
    ∃ A p f, events M A ∧ (∀ i, nat M i → M.app V (M.app A i) = M.app T i) ∧
      code M p ∧ reads_bits M A p ∧ represented M p f ∧ Word.allBasic h f ∧
      namesReal M Q T f ∧ ∀ r k, real M r → nat M k → (digit M f k r ↔ event M (M.app A k) r) := by
  obtain ⟨B,q,u,b,e,c,a,r,o,l⟩ := read_selected h (by_classes h t m) d
  have y (i) (ni : nat M i) := (class_member h z t (m.2 _ ni).1 (e _ ni)).2
  refine ⟨B,q,u,b,y,c,a,r,o,⟨m,(Word.allBasic_iff h _).mp o,?_⟩,l⟩
  intro i ni
  rw [← y _ ni]
  exact interpretation_of h z (t.2.2.1 _ (b.2 _ ni)) fun x rx => l x i rx ni

theorem name_of_read (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (m : codedMap M f) : ∃ T, namesReal M Q T f := by
  obtain ⟨p,c,r⟩ := m.2
  obtain ⟨B,⟨⟨_,a⟩,u⟩,e⟩ := separate_outputs h d c
  obtain ⟨T,v,q⟩ := h.tabulate (D := M.omega) (Y := Q) (fun i y => M.app V (M.app B i) = y)
    (someQ (both (cell 4 3 0) (cell 5 0 1))) (push B fun _ => V)
    (by
      intro i ni y _
      simp only [some_ok,both_ok,cell_ok _ h,push,h.cell_app a ni,exists_eq_left']
      exact h.cell_app t.2.1 ((t.1 _).mpr (u _ ni)) y)
    (fun _ ni => ⟨_,(t.2.1.2 _ ((t.1 _).mpr (u _ ni))).1,rfl,fun _ b => b.symm⟩)
  refine ⟨T,v,m,?_⟩
  intro i ni
  rw [← q i ni]
  exact interpretation_of h z (t.2.2.1 _ (u _ ni)) fun x rx =>
    (r x i rx ni).trans (e i ni x rx).symm

theorem bottom : ∃ q, code M q ∧ ∀ x, real M x → ¬event M q x := by
  obtain ⟨q,c,e⟩ := as_event h (P := fun x => M.app x M.empty = M.one ∧ ¬M.app x M.empty = M.one)
    (conj h (left_code h) (complement h (left_code h))) (fun _ _ => Iff.rfl)
  exact ⟨q,c,fun x rx u => ((e _ rx).mp u).2 ((e _ rx).mp u).1⟩

theorem named_bits {f g : M.obj} (z : choice M) (t : classes M C Q V)
    (u : namesReal M Q T f) (v : namesReal M Q T g) (i : M.obj) (ni : nat M i) :
    aeEq M (digit M f i) (digit M g i) := by
  obtain ⟨a,r,e⟩ := (t.2.2.2 _).mp (u.1.2 _ ni).1
  have b := self_class h r e
  have l := ((v.2.2 _ ni _).mp b).2
  exact ae_eq_trans h z ((u.2.2 _ ni _).mp b).2 ⟨l.2,l.1⟩

theorem simultaneous_agreement (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (u : namesReal M Q T f) (v : namesReal M Q T g) :
    coinNull M (fun x => M.app f x ≠ M.app g x) := by
  obtain ⟨p,b,e⟩ := u.2.1.2
  obtain ⟨q,c,r⟩ := v.2.1.2
  have a := given h b
  have j := given h c
  obtain ⟨s,w,m⟩ := export_code h (disj h (conj h a (complement h j)) (conj h j (complement h a)))
  obtain ⟨B,y,l⟩ := separate_outputs h d w
  have test (i) (ni : nat M i) (x) (rx : real M x) :
      event M (M.app B i) x ↔
       (digit M f i x ∧ ¬digit M g i x) ∨ (digit M g i x ∧ ¬digit M f i x) := by
    simp only [digit,e _ _ rx ni,r _ _ rx ni]
    exact (l _ ni _ rx).trans (m ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩)
  obtain ⟨o,co,no⟩ := bottom h
  have step (i) (ni : nat M i) : aeLe M (event M (M.app B i)) (event M o) := by
    have g' := named_bits h z t u v i ni
    exact null_sub (null_union h z g'.1 g'.2) fun x rx e' => (test _ ni x rx).mp e'.1
  refine null_sub (sigma_bound h z d y co step) ?_
  intro x rx ne
  refine ⟨?_,no _ rx⟩
  apply Classical.byContradiction
  intro fail
  apply ne
  apply h.bit_ext (Word.image u.2.1.1 rx) (Word.image v.2.1.1 rx)
  intro i ni
  exact ⟨fun k => Classical.byContradiction fun b' =>
    fail ⟨i,ni,(test _ ni _ rx).mpr (.inl ⟨k,b'⟩)⟩,
    fun k => Classical.byContradiction fun b' => fail ⟨i,ni,(test _ ni _ rx).mpr (.inr ⟨k,b'⟩)⟩⟩
end Brief824.Degree
