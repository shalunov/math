import Degree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Relative
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V A L D s : M.obj}

def disjointEvents (M : Sets.{u}) (A : M.obj) :=
  ∀ i j x, nat M i → nat M j → real M x →
    event M (M.app A i) x → event M (M.app A j) x → i = j

include h
theorem mix_wire (m : M.Map L M.omega D) (l : ∀ i, nat M i → real M (M.app L i)) :
    RelIn M (fun i j => M.app (M.app L j.val) i.val = M.one) := by
  refine rel_by h _ (someQ (both (cell 4 1 0) (cell 0 2 5))) (push L fun _ => M.one) ?_
  intro i j _
  simp only [some_ok,both_ok,cell_ok _ h,push,h.cell_app m j.property,exists_eq_left']
  exact h.cell_app (l _ j.property) i.property _

/-- A single real code for every output bit. Outside the union of the events
the result is the zero real. No choice or disjointness is needed here. -/
theorem mix_digits (a : events M A) (m : M.Map L M.omega D)
    (l : ∀ i, nat M i → real M (M.app L i)) :
    ∃ p f, represented M p f ∧ ∀ x i, real M x → nat M i →
      (digit M f i x ↔ ∃ j, nat M j ∧ event M (M.app A j) x ∧ M.app (M.app L j) i = M.one) := by
  obtain ⟨p,c,e⟩ := export_code h (some_of h (event_family h a) (mix_wire h m l))
  obtain ⟨f,b⟩ := h.read_function c
  refine ⟨p,f,b,?_⟩
  intro x i rx ni
  refine (b.2.2 _ _ rx ni).trans ((e ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩).trans ?_)
  exact ⟨fun ⟨j,o,r⟩ => ⟨_,j.property,r,o⟩,fun ⟨j,nj,r,o⟩ => ⟨⟨j,nj⟩,o,r⟩⟩

theorem mix_coded (a : events M A) (m : M.Map L M.omega D)
    (l : ∀ i, nat M i → real M (M.app L i)) (d : disjointEvents M A) :
    ∃ f, codedMap M f ∧ ∀ i x, nat M i → real M x → event M (M.app A i) x →
      M.app f x = M.app L i := by
  obtain ⟨p,f,b,e⟩ := mix_digits h a m l
  refine ⟨f,(codedMap_iff _).mpr ⟨p,b⟩,?_⟩
  intro i x ni rx u
  apply h.bit_ext (ZF.real_image b rx) (l i ni)
  intro k nk
  refine (e x k rx nk).trans ⟨?_,fun t => ⟨i,ni,u,t⟩⟩
  rintro ⟨j,nj,v,t⟩
  exact (d j i x nj ni rx v u) ▸ t

theorem mix_name (z : choice M) (wo : ∀ Y, ∃ R, wellOrder M Y R) (t : classes M C Q V)
    (a : events M A) (m : M.Map L M.omega D)
    (l : ∀ i, nat M i → real M (M.app L i)) (d : disjointEvents M A) :
    ∃ T f, namesReal M Q T f ∧ ∀ i x, nat M i → real M x → event M (M.app A i) x →
      M.app f x = M.app L i := by
  obtain ⟨f,b,e⟩ := mix_coded h a m l d
  obtain ⟨T,k⟩ := name_of_read h z wo t b
  exact ⟨T,f,k,e⟩

theorem constant_coded (u : real M s) : ∃ f, codedMap M f ∧ ∀ x, real M x → M.app f x = s := by
  have wire : RelIn M (fun i _ => M.app s i.val = M.one) := by
    refine rel_by h _ (cell 3 1 4) (push s fun _ => M.one) ?_
    intro i _ _
    rw [cell_ok _ h]
    exact h.cell_app u i.property _
  have full := disj h (left_code h) (complement h (left_code h))
  obtain ⟨p,c,e⟩ := export_code h (some_of h full wire)
  obtain ⟨f,b⟩ := h.read_function c
  refine ⟨f,(codedMap_iff _).mpr ⟨p,b⟩,?_⟩
  intro x rx
  apply h.bit_ext (ZF.real_image b rx) u
  intro i ni
  refine (b.2.2 _ _ rx ni).trans ((e ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩).trans ?_)
  exact ⟨fun ⟨_,t,_⟩ => t,fun t => ⟨zero h,t,Classical.em _⟩⟩

theorem constant_name (z : choice M) (wo : ∀ Y, ∃ R, wellOrder M Y R) (t : classes M C Q V)
    (u : real M s) : ∃ T f, namesReal M Q T f ∧ ∀ x, real M x → M.app f x = s := by
  obtain ⟨f,b,e⟩ := constant_coded h u
  obtain ⟨T,k⟩ := name_of_read h z wo t b
  exact ⟨T,f,k,e⟩
end Brief824.Degree
