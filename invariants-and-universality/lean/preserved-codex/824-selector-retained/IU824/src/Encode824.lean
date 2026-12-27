import Function824
import Projection824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}

namespace ZF
open Syntax
variable (h : ZF M)
include h

theorem bit_iff_edge {p a b k : M.obj} (u : idx M a b k) :
    M.app p k = M.one ↔ edge M p a b := by
  constructor
  · exact fun e => ⟨k,u,e⟩
  · rintro ⟨l,v,e⟩
    rw [Address.index_unique h u v,e]

theorem unique_code {E p q : M.obj} (hp : real M p) (hq : real M q)
    (e : records M p E) (f : records M q E) : p = q := by
  apply h.bit_ext hp hq
  intro k nk
  obtain ⟨a,b,u⟩ := Address.address h k nk
  rw [h.bit_iff_edge u,h.bit_iff_edge u,← e a b u.1 u.2.1,← f a b u.1 u.2.1]

/-- A single real codes all edges of any internal relation on omega. -/
theorem encode (E : M.obj) : ∃ p, real M p ∧ records M p E := by
  obtain ⟨p,hp,u⟩ := h.characteristic
    (someQ (someQ (both (index 3 1 0 2) (cell 4 1 0)))) (push M.omega fun _ => E)
  refine ⟨p,hp,?_⟩
  intro a b na nb
  obtain ⟨k,ind⟩ := Address.index_total h na nb
  rw [← h.bit_iff_edge ind,u _ ind.2.2.1,some_ok]
  have l : ∀ x y, (both (index 3 1 0 2) (cell 4 1 0)).holds M.mem
      (push y (push x (push k (push M.omega fun _ => E)))) ↔ idx M x y k ∧ M.atPair E x y := by
    intro x y
    rw [both_ok,index_ok h _ _ _ _ _ rfl,cell_ok _ h]
    rfl
  constructor
  · exact fun e => ⟨a,(some_ok ..).mpr ⟨b,(l _ _).mpr ⟨ind,e⟩⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (some_ok ..).mp hx
    obtain ⟨v,t⟩ := (l x y).mp hy
    obtain ⟨rfl,rfl⟩ := Address.unique h ind v
    exact t

theorem ranked_code (E : M.obj) : Rank.wf M M.omega E ↔
    ∃ p, code M p ∧ records M p E ∧ ∀ q, code M q → records M q E → q = p := by
  constructor
  · intro wf
    obtain ⟨p,hp,e⟩ := h.encode E
    exact ⟨p,(code_record hp e).mpr wf,e,fun _ hq f => h.unique_code hq.1 hp f e⟩
  · rintro ⟨_,hp,e,_⟩
    exact (code_record hp.1 e).mp hp
end ZF

namespace Inner
variable (j : Inner N M)
/-- Read the exact same real as the edge code for a projecting relation
on numbered nodes. The old and new witness spaces can be different. -/
theorem same_real_projection {p E f g : N.obj}
    (hp : real N p) (e : records N p E)
    (hf : N.Map f N.omega N.two) (hg : N.Map g N.omega N.omega) :
    records M (j.i p) (j.i E) ∧
    ((¬ ∃ x, Path.projects M M.omega (j.i E) (j.i f) (j.i g) x) ↔
     (¬ ∃ x, Path.projects N N.omega E f g x)) ∧
    ((¬ ∃ x, Path.projects N N.omega E f g x) →
       ∃ G, Rank.ranking N N.omega E G ∧ Rank.ranking M M.omega (j.i E) (j.i G)) := by
  refine ⟨j.records_up hp e,?_,?_⟩
  · rw [← j.omega]
    exact Path.projection_absolute j (fun _ t => t) hf hg
  · intro none
    obtain ⟨G,hG,hG',_⟩ := Path.rank_survives j (fun _ t => t) hf hg none
    rw [j.omega] at hG'
    exact ⟨G,hG,hG'⟩
end Inner
end Brief824
