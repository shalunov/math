import PasteMatrix824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {A B : M.obj}

def rowEvent (A : M.obj) (c : Context M) (i : O M) :=
  I c.B (c.j.i (M.app A i.val)) c.x c.y

def firstRow (A : M.obj) (c : Context M) (i : O M) :=
  rowEvent A c i ∧ ∀ j : O M, M.mem j.val i.val → ¬ rowEvent A c j

def pastedBits (A B : M.obj) (c : Context M) (n : O M) :=
  ∃ i, firstRow A c i ∧ atCode (M.app B i.val) c n

include h
theorem first_row_code (a : events M A) : coded (firstRow A) := by
  have lt : RelIn M (fun i j => M.mem j.val i.val) :=
    rel_by h _ (.mem 0 1) (fun _ => M.empty) (fun _ _ _ => Iff.rfl)
  refine recode (requirements h (event_family h a) (diag h) lt) ?_
  intro c i
  exact and_congr ⟨fun t => t _ rfl,fun t _ e => e ▸ t⟩ Iff.rfl

theorem paste_code (a : events M A) (b : events M B) : coded (pastedBits A B) := by
  have mask := some_of h (first_row_code h a) (Principal.fst_in h)
  have together := conj h mask (event_matrix h b)
  refine recode (some_of h together (Indexed.flip h (Principal.snd_in h))) ?_
  intro c n
  have row (i : O M) : any (Principal.fst h) (firstRow A c) (pair h i n) ↔ firstRow A c i := by
    simp only [any,Principal.fst_eq,exists_eq_left]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,t,e⟩
    exact ⟨i,(row i).mp t,(mat_ok h _ c i n).mp e⟩
  · rintro ⟨i,t,e⟩
    exact ⟨_,⟨i,rfl⟩,(row i).mpr t,(mat_ok h _ c i n).mpr e⟩

theorem paste_first_code (a : events M A) (b : events M B) :
    ∃ p, code M p ∧ ∀ (c : Context M) (i : O M), firstRow A c i →
      ∀ n, (atCode p c n ↔ atCode (M.app B i.val) c n) := by
  obtain ⟨p,t,e⟩ := export_code h (paste_code h a b)
  refine ⟨p,t,?_⟩
  intro c i d n
  rw [e]
  refine ⟨?_,fun u => ⟨i,d,u⟩⟩
  rintro ⟨j,g,z⟩
  rcases h.omega_ord.2.2 _ _ i.property j.property with s|s|s
  · exact s.symm ▸ z
  · exact False.elim (g.2 _ s d.1)
  · exact False.elim (d.2 _ s g.1)

/-- Paste an internally indexed sequence of Borel real-valued maps, taking all
bits from the first enabled row, even when the domains overlap. -/
theorem paste_first (a : events M A) (b : events M B) :
    ∃ f, codedMap M f ∧ ∀ i, nat M i → ∀ r, real M r → event M (M.app A i) r →
      (∀ j, M.mem j i → ¬ event M (M.app A j) r) →
      ∀ n, nat M n → (M.app (M.app f r) n = M.one ↔ eval M (M.app B i) r r n) := by
  obtain ⟨p,c,e⟩ := paste_first_code h a b
  obtain ⟨f,d⟩ := h.read_function c
  refine ⟨f,(codedMap_iff _).mpr ⟨p,d⟩,?_⟩
  intro i ni r rr g z n nn
  exact (d.2.2 r n rr nn).trans
    (e ⟨M,same h,r,r,rr,rr⟩ ⟨i,ni⟩ ⟨g,fun j v => z j.val v⟩ ⟨n,nn⟩)

end Brief824.Degree
