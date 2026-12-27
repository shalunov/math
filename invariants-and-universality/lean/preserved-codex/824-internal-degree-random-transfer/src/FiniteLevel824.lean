import FiniteCoin824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def levelWords (M : Sets.{u}) (n T : M.obj) := ∀ t, M.mem t T ↔ M.Map t n M.two
def subF (s t : Nat) := Formula.all (.imp (.mem 0 (s+1)) (.mem 0 (t+1)))
variable {n s t u : M.obj}
include h

omit h in
theorem sub_of_prefix {D : M.obj} (a : M.Map s n M.two) (b : M.Map t D M.two)
    (e : M.sub n D) (k : Word.begins M t n s) : M.sub s t := by
  intro x c
  obtain ⟨i,w,rfl⟩ := a.1 _ c
  rw [← k i w]
  exact (b.2 _ (e i w)).2

theorem two_children (a : M.Map s n M.two) :
    ∃ x y, M.Map x (M.succ n) M.two ∧ M.Map y (M.succ n) M.two ∧
      ∀ t, M.Map t (M.succ n) M.two → (M.sub s t ↔ t = x ∨ t = y) := by
  have mk (b) (d : M.mem b M.two) :
      ∃ x, M.Map x (M.succ n) M.two ∧ M.sub s x ∧ M.app x n = b := by
    let P := fun i y => (i = n ∧ y = b) ∨ M.atPair s i y
    obtain ⟨x,m,e⟩ := h.tabulate (D := M.succ n) (Y := M.two) P
      (either (both (.eq 2 3) (.eq 0 4)) (cell 5 2 0)) (push n (push b fun _ => s)) (by
        intro i _ y _
        simp only [either_ok,both_ok,eq_ok,cell_ok _ h,push,P]) (by
        intro i u'
        rcases (h.succ_iff ..).mp u' with rfl|g
        · refine ⟨b,d,.inl ⟨rfl,rfl⟩,?_⟩
          rintro z (p|p)
          · exact p.2
          · exact False.elim (h.no_loop _ (h.fmap a p).1)
        · refine ⟨_,(a.2 _ g).1,.inr (a.2 _ g).2,?_⟩
          rintro z (p|p)
          · exact False.elim (h.no_loop _ (p.1 ▸ g))
          · exact (h.fmap a p).2.symm)
    refine ⟨x,m,sub_of_prefix a m (fun _ w => (h.succ_iff ..).mpr (.inr w)) ?_,?_⟩
    · intro i j
      have b' := (e i ((h.succ_iff ..).mpr (.inr j))).resolve_left
        fun p => h.no_loop _ (p.1 ▸ j)
      exact (h.fmap a b').2.symm
    · exact ((e _ ((h.succ_iff ..).mpr (.inl rfl))).resolve_right
        (fun p => h.no_loop _ (h.fmap a p).1)).2
  obtain ⟨x,m,b,e⟩ := mk M.empty (h.zero_le (one h).property)
  obtain ⟨y,r,c,g⟩ := mk M.one ((h.succ_iff ..).mpr (.inl rfl))
  refine ⟨x,y,m,r,?_⟩
  intro t v
  constructor
  · intro d
    have eq (l) (p : M.Map l (M.succ n) M.two) (q : M.sub s l) (w : M.app t n = M.app l n) :
        t = l := by
      apply h.graph_ext v p
      intro i j
      rcases (h.succ_iff ..).mp j with rfl|u
      · exact w
      · exact (h.fmap v (d _ (a.2 i u).2)).2.trans (h.fmap p (q _ (a.2 i u).2)).2.symm
    exact (h.bool_choice (v.2 _ ((h.succ_iff ..).mpr (.inl rfl))).1).imp
      (fun l => eq x m b (l.trans e.symm)) (fun l => eq y r c (l.trans g.symm))
  · rintro (rfl|rfl)
    · exact b
    · exact c

theorem level_exists (nn : nat M n) : ∃ T, levelWords M n T := by
  obtain ⟨H,a⟩ := Game.finite_domain h
  obtain ⟨T,t⟩ := h.separation (mapGraph 0 1 2) (push n fun _ => M.two) H
  refine ⟨T,?_⟩
  intro x
  rw [t,mapGraph_ok h]
  exact ⟨And.right,fun g => ⟨(a _).mpr ⟨⟨_,nn⟩,g⟩,g⟩⟩

theorem child_level (nn : nat M n) {S T : M.obj} (a : levelWords M n S)
    (b : levelWords M (M.succ n) T) (f : finite M S) : finite M T := by
  obtain ⟨k,nk,g,m,_,o⟩ := f
  obtain ⟨R,r⟩ := h.separation (someQ (someQ (both (ord 2 1 0)
    (someQ (both (cell 4 2 0) (subF 0 1)))))) (fun _ => g) (prodBound M k T)
  have e (i) (ik : M.mem i k) (x) (t : M.mem x T) : M.atPair R i x ↔ M.sub (M.app g i) x := by
    rw [Sets.atPair,r,and_iff_right (bounded_pair h ik t)]
    simp only [some_ok,both_ok,ord_ok _ h,cell_ok _ h,subF,all_ok,imp_ok,mem_ok,push]
    constructor
    · rintro ⟨_,_,p,_,u',v⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj p
      rw [(h.fmap m u').2]
      exact v
    · exact fun v => ⟨_,_,rfl,_,(m.2 _ ik).2,v⟩
  apply finite_pairs h (R := R) nk
  · intro i ik
    obtain ⟨x,y,z,w,l⟩ := two_children h ((a _).mp (m.2 i ik).1)
    exact ⟨x,y,(b _).mpr z,(b _).mpr w,fun _ t => (e _ ik _ t).trans (l _ ((b _).mp t))⟩
  · intro x t
    have mx := (b x).mp t
    obtain ⟨y,ry,u'⟩ := Game.continuation h (n := ⟨_,h.succ_nat nn⟩) mx
    obtain ⟨z,mz,v⟩ := Game.initial h ry ⟨_,nn⟩
    obtain ⟨i,ik,j⟩ := o _ ((a _).mpr mz)
    refine ⟨i,ik,(e _ ik x t).mpr ?_⟩
    rw [j]
    exact sub_of_prefix mz mx (fun _ e' => (h.succ_iff ..).mpr (.inr e'))
      fun l d => (u' _ ((h.succ_iff ..).mpr (.inr d))).symm.trans (v l d)
end Brief824.Degree
