import CoinSigma824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {C Q V T p q A : M.obj}
def interpretation (M : Sets.{u}) (P : M.obj → Prop) (U : M.obj) :=
  ∀ q, M.mem q U ↔ code M q ∧ aeEq M P (event M q)
def denotesEvent (M : Sets.{u}) (P : M.obj → Prop) :=
  ∃ p, code M p ∧ ∀ x, real M x → (event M p x ↔ P x)
def lub (M : Sets.{u}) (Q T U : M.obj) :=
  M.mem U Q ∧ (∀ i, nat M i → belowClass M (M.app T i) U) ∧
    ∀ W, M.mem W Q → (∀ i, nat M i → belowClass M (M.app T i) W) → belowClass M U W
include h
theorem as_event {F : Family M} {P : M.obj → Prop} (a : coded F)
    (e : ∀ x (rx : real M x), F ⟨M,same h,x,x,rx,rx⟩ (zero h) ↔ P x) :
    denotesEvent M P := by
  obtain ⟨p,cp,b⟩ := export_code h a
  exact ⟨p,cp,fun x rx => (b ⟨M,same h,x,x,rx,rx⟩ (zero h)).trans (e x rx)⟩

theorem event_not (a : code M p) : denotesEvent M (fun x => ¬event M p x) :=
  as_event h (complement h (membership h a)) fun _ _ => Iff.rfl

theorem event_and (a : code M p) (b : code M q) :
    denotesEvent M (fun x => event M p x ∧ event M q x) :=
  as_event h (conj h (membership h a) (membership h b)) fun _ _ => Iff.rfl

theorem event_sup (a : events M A) :
    denotesEvent M (fun x => ∃ i, nat M i ∧ event M (M.app A i) x) := by
  refine as_event h (some_of h (event_family h a) (all_rel h)) ?_
  intro x rx
  exact ⟨fun ⟨i,_,e⟩ => ⟨_,i.property,e⟩,fun ⟨i,b,e⟩ => ⟨⟨i,b⟩,trivial,e⟩⟩

theorem by_classes (t : classes M C Q V) (m : M.Map T M.omega Q) :
    alternatives M T := by
  refine ⟨⟨Q,m⟩,?_⟩
  intro i ni
  obtain ⟨x,a,u⟩ := (t.2.2.2 _).mp (m.2 _ ni).1
  exact ⟨h.ne_empty (self_class h a u),fun _ r => ((u _).mp r).1⟩

theorem class_member (z : choice M) (t : classes M C Q V) {U : M.obj}
    (a : M.mem U Q) (b : M.mem p U) : code M p ∧ M.app V p = U := by
  obtain ⟨q,c,e⟩ := (t.2.2.2 _).mp a
  obtain ⟨r,g⟩ := (e _).mp b
  exact ⟨r,((quotient_eq h z t r c).mpr ⟨g.2,g.1⟩).trans (value_unique h (t.2.2.1 q c) e)⟩

theorem countable_sup (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (m : M.Map T M.omega Q) :
    ∃ A p, events M A ∧ (∀ i, nat M i → M.app V (M.app A i) = M.app T i) ∧
      code M p ∧ (∀ x, real M x → (event M p x ↔ ∃ i, nat M i ∧ event M (M.app A i) x)) ∧
      lub M Q T (M.app V p) := by
  obtain ⟨B,a,u⟩ := choose_events h (by_classes h t m) d
  obtain ⟨s,b,e⟩ := event_sup h a
  have r (i) (ni : nat M i) := (class_member h z t (m.2 _ ni).1 (u _ ni)).2
  refine ⟨B,s,a,r,b,e,(t.2.1.2 _ ((t.1 _).mpr b)).1,?_,?_⟩
  · intro i ni
    rw [← r i ni,quotient_le h z t (a.2 _ ni) b]
    exact ae_of h fun _ rx w => (e _ rx).mpr ⟨i,ni,w⟩
  · intro W w j
    obtain ⟨q',cq,v⟩ := (t.2.2.2 _).mp w
    have o := value_unique h (t.2.2.1 _ cq) v
    rw [← o,quotient_le h z t b cq]
    apply ae_trans h z (ae_of h fun x rx => (e x rx).mp)
    refine sigma_bound h z d a cq ?_
    intro i ni
    rw [← quotient_le h z t (a.2 _ ni) cq,r _ ni,o]
    exact j _ ni
end Brief824.Degree
