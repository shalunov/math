import Pairing824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}
namespace Syntax

def mapGraph (g X Y : Nat) :=
  both (.all (.imp (.mem 0 (g+1)) (someQ (someQ
    (both (.mem 1 (X+3)) (both (.mem 0 (Y+3)) (ord 2 1 0)))))))
    (.all (.imp (.mem 0 (X+1)) (someQ
      (both (cell (g+2) 1 0) (.all (.imp (cell (g+3) 2 0) (.eq 0 1)))))))
def inject (g : Nat) : Formula :=
  .all (.all (.all (.imp (cell (g+3) 2 0) (.imp (cell (g+3) 1 0) (.eq 2 1)))))
def surject (g X Y : Nat) : Formula :=
  .all (.imp (.mem 0 (Y+1)) (someQ (both (.mem 0 (X+2)) (cell (g+2) 0 1))))
def sizeEq (X Y : Nat) :=
  someQ (both (mapGraph 0 (X+1) (Y+1)) (both (inject 0) (surject 0 (X+1) (Y+1))))
def index (w a b k : Nat) :=
  both (.mem a w) (both (.mem b w) (both (.mem k w)
    (someQ (both (sizeEq (k+1) 0) (.all (equiv (.mem 0 1)
      (segmem (w+2) (a+2) (b+2) 0)))))))
def arc (w one p a b : Nat) :=
  someQ (both (index (w+1) (a+1) (b+1) 0) (cell (p+1) 0 (one+1)))

variable (h : ZF M) (s : Nat → M.obj)
include h
theorem mapGraph_ok (g X Y : Nat) :
    (mapGraph g X Y).holds M.mem s ↔ M.Map (s g) (s X) (s Y) := by
  rw [h.map_via_cells]
  simp only [mapGraph,both_ok,all_ok,imp_ok,some_ok,mem_ok,eq_ok,ord_ok _ h,cell_ok _ h,push]
theorem inject_ok (g X Y : Nat) (hg : M.Map (s g) (s X) (s Y)) :
    (inject g).holds M.mem s ↔ M.InjOn (s g) (s X) := by
  simp only [inject,all_ok,imp_ok,eq_ok,cell_ok _ h,push]
  constructor
  · intro H x y hx hy e
    apply H x y _ (hg.2 x hx).2
    rw [e]
    exact (hg.2 y hy).2
  · intro H x y z xz yz
    obtain ⟨hx,ex⟩ := h.fmap hg xz
    obtain ⟨hy,ey⟩ := h.fmap hg yz
    exact H x y hx hy (ex.trans ey.symm)
theorem surject_ok (g X Y : Nat) (hg : M.Map (s g) (s X) (s Y)) :
    (surject g X Y).holds M.mem s ↔ M.Onto (s g) (s X) (s Y) := by
  simp only [surject,all_ok,imp_ok,some_ok,both_ok,mem_ok,cell_ok _ h,push]
  constructor
  · intro H y hy
    obtain ⟨x,hx,xy⟩ := H y hy
    exact ⟨x,hx,(h.fmap hg xy).2⟩
  · intro H y hy
    obtain ⟨x,hx,rfl⟩ := H y hy
    exact ⟨x,hx,(hg.2 _ hx).2⟩
theorem sizeEq_ok (X Y : Nat) :
    (sizeEq X Y).holds M.mem s ↔ M.Equinum (s X) (s Y) := by
  unfold sizeEq Sets.Equinum
  rw [some_ok]
  apply exists_congr
  intro g
  rw [both_ok,mapGraph_ok h]
  apply and_congr_right
  intro hg
  rw [both_ok,inject_ok h _ 0 (X+1) (Y+1) hg,surject_ok h _ _ _ _ hg]
  rfl
theorem index_ok (w a b k : Nat) (hw : s w = M.omega) :
    (index w a b k).holds M.mem s ↔ idx M (s a) (s b) (s k) := by
  have seg : ∀ S, (.all (equiv (.mem 0 1) (segmem (w+2) (a+2) (b+2) 0)) : Formula).holds
      M.mem (push S s) ↔ segment M (s a) (s b) S := by
    intro S
    rw [all_ok]
    apply forall_congr'
    intro t
    rw [equiv_ok,mem_ok,segmem_ok h (push t (push S s)) (w+2) _ _ _ hw]
    rfl
  simp only [index,both_ok,mem_ok,hw,some_ok,sizeEq_ok h,seg,push]
  obtain ⟨S,hs⟩ := h.segment_exists (s a) (s b)
  rw [idx_segment h hs]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨T,e,t⟩
    have eq := h.ext T S fun x => (t x).trans (hs x).symm
    exact eq ▸ e
  · exact fun e => ⟨S,e,hs⟩
theorem arc_ok (w one p a b : Nat) (hw : s w = M.omega) (ho : s one = M.one)
    (hp : real M (s p)) : (arc w one p a b).holds M.mem s ↔ edge M (s p) (s a) (s b) := by
  rw [arc,some_ok]
  apply exists_congr
  intro k
  rw [both_ok,index_ok h (push k s) (w+1) _ _ _ hw,cell_ok _ h]
  change idx M (s a) (s b) k ∧ M.atPair (s p) k (s one) ↔ _
  rw [ho]
  apply and_congr_right
  intro hk
  refine ⟨fun e => (h.fmap hp e).2,?_⟩
  intro e
  rw [← e]
  exact (hp.2 _ hk.2.2.1).2
end Syntax

def records (M : Sets.{v}) (p E : M.obj) :=
  ∀ a b, nat M a → nat M b → (M.atPair E a b ↔ edge M p a b)

namespace ZF
open Syntax
theorem graph_exists (h : ZF M) {p : M.obj} (hp : real M p) :
    ∃ E, records M p E := by
  let formula := someQ (someQ (both (ord 2 1 0) (arc 3 4 5 1 0)))
  let s := push M.omega (push M.one fun _ => p)
  obtain ⟨E,hE⟩ := h.separation formula s (M.power (M.power M.omega))
  have spec : ∀ t, formula.holds M.mem (push t s) ↔ ∃ a b, t = M.ordered a b ∧ edge M p a b := by
    intro t
    unfold formula
    rw [some_ok]
    apply exists_congr
    intro a
    rw [some_ok]
    apply exists_congr
    intro b
    rw [both_ok,ord_ok _ h,arc_ok h _ _ _ _ _ _ rfl rfl hp]
    rfl
  refine ⟨E,fun a b ha hb => ?_⟩
  unfold Sets.atPair
  rw [hE,spec]
  constructor
  · rintro ⟨_,x,y,e,t⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj e
    exact t
  · exact fun e => ⟨h.ordered_in ha hb,a,b,rfl,e⟩
end ZF

theorem code_record {p E : M.obj} (hp : real M p) (e : records M p E) :
    code M p ↔ Rank.wf M M.omega E := by
  constructor
  · intro c S sub ne
    obtain ⟨x,hx,minx⟩ := c.2 S sub ne
    exact ⟨x,hx,fun y hy xy => minx y hy ((e _ _ (sub _ hx) (sub _ hy)).mp xy)⟩
  · intro wf
    refine ⟨hp,fun S sub ne => ?_⟩
    obtain ⟨x,hx,minx⟩ := wf S sub ne
    exact ⟨x,hx,fun y hy xy => minx y hy ((e _ _ (sub _ hx) (sub _ hy)).mpr xy)⟩

namespace Inner
variable (j : Inner N M)
theorem records_up {p E : N.obj} (hp : real N p) (e : records N p E) :
    records M (j.i p) (j.i E) := by
  intro a b ha hb
  obtain ⟨x,hx,rfl⟩ := j.nat_back ha
  obtain ⟨y,hy,rfl⟩ := j.nat_back hb
  rw [j.at_pair,j.edge_iff hp,e x y hx hy]

/-- The condition that a given real is a well-founded code is absolute.
New subsets of the old omega are allowed in the outer well-foundedness test. -/
theorem code_iff (p : N.obj) : code M (j.i p) ↔ code N p := by
  by_cases hp : real N p
  · obtain ⟨E,e⟩ := j.inside.graph_exists hp
    rw [code_record hp e,code_record ((j.real_iff ..).mpr hp) (j.records_up hp e),
      ← j.omega,j.wf_iff]
  · exact ⟨fun c => False.elim (hp ((j.real_iff ..).mp c.1)),fun c => False.elim (hp c.1)⟩
end Inner
end Brief824
