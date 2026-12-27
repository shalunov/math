import EventRead824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def alternatives (M : Sets.{u}) (T : M.obj) :=
  (∃ D, M.Map T M.omega D) ∧ ∀ i, nat M i →
    M.app T i ≠ M.empty ∧ ∀ p, M.mem p (M.app T i) → code M p

def firstCode (M : Sets.{u}) (T E i p : M.obj) :=
  M.mem p (M.app T i) ∧ ∀ q, M.mem q (M.app T i) → ¬M.atPair E p q

variable {T : M.obj}
include h in
theorem choose_events (a : alternatives M T) (choiceOn : ∀ A, ∃ E, wellOrder M A E) :
    ∃ A, events M A ∧ ∀ i, nat M i → M.mem (M.app A i) (M.app T i) := by
  obtain ⟨C,c⟩ := h.cantor_exists
  obtain ⟨E,w,t,_⟩ := choiceOn C
  obtain ⟨⟨D,m⟩,e⟩ := a
  have sub (i) (ni : nat M i) : M.sub (M.app T i) C :=
    fun p b => (c _).mpr ((e i ni).2 p b).1
  have total (i) (ni : nat M i) :
      ∃ p, M.mem p C ∧ firstCode M T E i p ∧ ∀ q, firstCode M T E i q → q = p := by
    obtain ⟨p,b,d⟩ := w _ (sub i ni) (e i ni).1
    refine ⟨p,sub i ni _ b,⟨b,d⟩,?_⟩
    intro q v
    exact (t q p (sub i ni _ v.1) (sub i ni _ b)).resolve_right
      fun z => z.elim (v.2 _ b) (d _ v.1)
  let f := someQ (both (cell 4 3 0) (both (.mem 1 0)
    (.all (.imp (.mem 0 1) (neg (cell 6 2 0))))))
  obtain ⟨A,b,r⟩ := h.tabulate (D := M.omega) (Y := C) (firstCode M T E) f (push T fun _ => E)
    (by
      intro i ni p _
      simp only [f,some_ok,both_ok,cell_ok _ h,push,all_ok,imp_ok,mem_ok,neg_ok,
        h.cell_app m ni,exists_eq_left']
      rfl) total
  exact ⟨A,⟨⟨C,b⟩,fun i ni => (e i ni).2 _ (r i ni).1⟩,fun i ni => (r i ni).1⟩

theorem read_selected (a : alternatives M T) (choiceOn : ∀ A, ∃ E, wellOrder M A E) :
    ∃ A p f, events M A ∧ (∀ i, nat M i → M.mem (M.app A i) (M.app T i)) ∧
      code M p ∧ reads_bits M A p ∧ represented M p f ∧ Word.allBasic h f ∧
      ∀ r k, real M r → nat M k → (M.app (M.app f r) k = M.one ↔ I M (M.app A k) r r) := by
  obtain ⟨A,e,b⟩ := choose_events h a choiceOn
  obtain ⟨p,f,t⟩ := inner_reader h e
  exact ⟨A,p,f,e,b,t⟩
end Brief824.Degree
