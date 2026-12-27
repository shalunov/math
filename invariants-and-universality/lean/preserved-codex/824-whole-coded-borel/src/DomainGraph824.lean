import DomainGraphPlay824

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Game Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

namespace DomainGraph

/-- The variable s is the entire strategy real returned by the code q at r.
Slot zero gives the side and the indexed history slots give the replies. -/
def guardF (w z o W E P r s : Nat) (two : Nat) : Formula :=
  .all (.imp (mapGraph 0 (w+1) (two+1))
    (.imp (followsF (w+1) (z+1) (o+1) (W+1) (E+1) (s+1) 0)
      (equiv (cell (P+1) (r+1) 0) (cell (s+1) (z+1) (o+1)))))

def winsF (w z o b W E P d q : Nat) : Formula :=
  .all (.imp (mapGraph 0 (w+1) (b+1))
    (.imp (eventF (w+1) (z+1) (o+1) (b+1) (d+1) 0)
      (.all (.imp (ReadSyntax.graph (w+2) (z+2) (o+2) (b+2) (q+2) 1 0)
        (guardF (w+2) (z+2) (o+2) (W+2) (E+2) (P+2) 1 0 (b+2))))))

variable (v : Nat → M.obj)
include h

theorem guard_ok (w z o W E P r s b : Nat) (a : v w = M.omega) (u : v z = M.empty)
    (c : v o = M.one) (d : v b = M.two) (rs : real M (v s)) (rr : real M (v r))
    {p : M.obj} (j : ∀ r x, real M r → real M x → (M.atPair (v P) r x ↔ I M p x r)) :
    (guardF w z o W E P r s b).holds M.mem v ↔
      ∀ x, real M x → ∀ side : Bool, (onBit M (v s) (zero h) ↔ side = true) →
        follows h (v W) (v E) (v s) x side → (I M p x (v r) ↔ side = true) := by
  rw [guardF,all_ok]
  refine forall_congr' fun x => ?_
  rw [imp_ok,mapGraph_ok h]
  simp only [push,a,d]
  refine imp_congr_right fun rx => ?_
  have y (side : Bool) (sel : onBit M (v s) (zero h) ↔ side = true) :=
    follows_ok h (push x v) (w+1) (z+1) (o+1) (W+1) (E+1) (s+1) 0 a u c rs rx sel
  rw [imp_ok,equiv_ok,cell_ok _ h,cell_ok _ h]
  simp only [push,u,c,j _ _ rr rx,h.cell_app rs h.zero_nat]
  constructor
  · intro g side sel play
    exact (g ((y side sel).mpr play)).trans sel
  · intro g play
    obtain ⟨side,sel⟩ : ∃ side : Bool, onBit M (v s) (zero h) ↔ side = true := by
      by_cases e : onBit M (v s) (zero h)
      · exact ⟨true,iff_of_true e rfl⟩
      · exact ⟨false,iff_of_false e Bool.false_ne_true⟩
    exact (g side sel ((y side sel).mp play)).trans sel.symm

theorem wins_ok (w z o b W E P d q : Nat) (a : v w = M.omega) (u : v z = M.empty)
    (c : v o = M.one) (e : v b = M.two) {p f : M.obj}
    (j : ∀ r x, real M r → real M x → (M.atPair (v P) r x ↔ I M p x r))
    (cd : code M (v d)) (rf : represented M (v q) f) :
    (winsF w z o b W E P d q).holds M.mem v ↔ validOn h (v W) (v E) p (v d) f := by
  rw [winsF,all_ok]
  refine forall_congr' fun r => ?_
  rw [imp_ok,mapGraph_ok h]
  simp only [push,a,e]
  refine imp_congr_right fun rr => ?_
  rw [imp_ok,event_ok h (push r v) (w+1) (z+1) (o+1) (b+1) (d+1) 0 a u c e cd.1 rr]
  refine imp_congr_right fun _ => ?_
  rw [all_ok]
  have t (s : M.obj) := ReadSyntax.graph_ok h (push s (push r v))
    (w+2) (z+2) (o+2) (b+2) (q+2) 1 0 a u c e rf.2.1 rr
  have m (s : M.obj) (rs : real M s) := guard_ok h (push s (push r v))
    (w+2) (z+2) (o+2) (W+2) (E+2) (P+2) 1 0 (b+2) a u c e rs rr j
  have read : Brief824.reads M (v q) r (M.app f r) :=
    ⟨ZF.real_image rf rr,fun i => rf.2.2 _ i rr⟩
  simp only [imp_ok,t]
  constructor
  · exact fun g => (m _ read.1).mp (g _ read)
  · intro g s rs
    have y : s = M.app f r := h.bit_ext rs.1 read.1 fun i ni =>
      (rs.2 i ni).trans (read.2 i ni).symm
    subst s
    exact (m _ read.1).mpr g
end DomainGraph

open DomainGraph

/-- For a fixed game this is a set in the original structure. Its two
arguments range over codes of the domain and of the proposed selector. -/
theorem winning_graph {p W E : M.obj} (cp : code M p) (w : Approx.works M W)
    (t : Game.turns M E) :
    ∃ G, ∀ d q, code M d → code M q → ∀ f, represented M q f →
      (M.atPair G d q ↔ Game.chooses h W E p d f) := by
  obtain ⟨P,j⟩ := payoff_graph h cp
  obtain ⟨C,y⟩ := code_domain h
  let v := push M.omega (push M.empty (push M.one (push M.two (push W (push E fun _ => P)))))
  let form := someQ (someQ (both (ord 2 1 0)
    (both (.mem 4 8) (winsF 3 4 5 6 7 8 9 1 0))))
  obtain ⟨G,g⟩ := h.separation form v (prodBound M C C)
  refine ⟨G,?_⟩
  intro d q cd cq f rf
  rw [Sets.atPair,g,and_iff_right (bounded_pair h ((y _).mpr cd) ((y _).mpr cq)),
    chooses_iff h w rf.1]
  let s := push q (push d (push (M.ordered d q) v))
  have eq := wins_ok h s 3 4 5 6 7 8 9 1 0 rfl rfl rfl rfl j cd rf
  simp only [form,some_ok,both_ok,ord_ok _ h,mem_ok,push]
  constructor
  · rintro ⟨a,b,r,_,l⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj r
    exact eq.mp l
  · exact fun l => ⟨d,q,rfl,t.2.1,eq.mpr l⟩

end Brief824.Degree
