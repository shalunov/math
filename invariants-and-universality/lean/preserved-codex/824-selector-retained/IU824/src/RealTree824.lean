import Encode824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Tree
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}
open Syntax
/-- The number of a vertex decomposes as ((tag, spare), digit). A nonzero
tag contributes bit one. Spare allows arbitrarily many vertices with the
same bit and witness digit. All labels are recoverable from node numbers. -/
def label (M : Sets.{u}) (i a k : M.obj) :=
  ∃ u c, idx M u k i ∧ idx M a c u

def projection (M : Sets.{u}) (p x : M.obj) :=
  real M p ∧ real M x ∧ ∃ y b, regVec M y ∧ regVec M b ∧
    ∀ n, nat M n →
      edge M p (M.app b n) (M.app b (M.succ n)) ∧
      ∃ a, label M (M.app b n) a (M.app y n) ∧ (M.app x n = M.one ↔ a ≠ M.empty)

variable (h : ZF M)
include h

theorem label_total {i : M.obj} (ni : nat M i) : ∃ a k, label M i a k := by
  obtain ⟨u,k,e⟩ := Address.address h _ ni
  obtain ⟨a,c,f⟩ := Address.address h _ e.1
  exact ⟨a,k,u,c,e,f⟩

theorem label_unique {i a k a' k' : M.obj} (p : label M i a k) (q : label M i a' k') :
    a = a' ∧ k = k' := by
  obtain ⟨u,c,e,f⟩ := p
  obtain ⟨v,d,g,t⟩ := q
  obtain ⟨rfl,rfl⟩ := Address.unique h e g
  exact ⟨(Address.unique h f t).1,rfl⟩

def labF (w i a k : Nat) :=
  someQ (someQ (both (index (w+2) 1 (k+2) (i+2)) (index (w+2) (a+2) 0 1)))
theorem lab_ok (s : Nat → M.obj) (w i a k : Nat) (hw : s w = M.omega) :
    (labF w i a k).holds M.mem s ↔ label M (s i) (s a) (s k) := by
  rw [labF,some_ok]
  apply exists_congr
  intro u
  rw [some_ok]
  apply exists_congr
  intro c
  let s' := push c (push u s)
  rw [both_ok,index_ok h s' (w+2) _ _ _ hw,index_ok h s' (w+2) _ _ _ hw]
  rfl

theorem labels :
    ∃ f g, M.Map f M.omega M.two ∧ M.Map g M.omega M.omega ∧
      ∀ i, nat M i → ∃ a, label M i a (M.app g i) ∧ (M.app f i = M.one ↔ a ≠ M.empty) := by
  let q := someQ (someQ (both (labF 4 3 1 0) (ord 2 3 0)))
  let s := fun _ : Nat => M.omega
  have spec : ∀ i t, q.holds M.mem (push t (push i s)) ↔
      ∃ a k, label M i a k ∧ t = M.ordered i k := by
    intro i t
    unfold q
    rw [some_ok]
    apply exists_congr
    intro a
    rw [some_ok]
    apply exists_congr
    intro k
    rw [both_ok,lab_ok h _ _ _ _ _ rfl,ord_ok _ h]
    rfl
  obtain ⟨g,hg⟩ := h.replacement q s M.omega (by
    intro i ni
    obtain ⟨a,k,e⟩ := label_total h ni
    refine ⟨_,(spec _ _).mpr ⟨a,k,e,rfl⟩,?_⟩
    intro z hz
    obtain ⟨b,l,lbl,rfl⟩ := (spec _ _).mp hz
    rw [(label_unique h lbl e).2])
  have gp : ∀ i k, M.atPair g i k ↔ ∃ a, label M i a k := by
    intro i k
    constructor
    · intro e
      obtain ⟨j,_,eq⟩ := (hg _).mp e
      obtain ⟨a,l,lb,o⟩ := (spec _ _).mp eq
      obtain ⟨rfl,rfl⟩ := h.ordered_inj o
      exact ⟨a,lb⟩
    · rintro ⟨a,u,c,l,r⟩
      exact (hg _).mpr ⟨i,l.2.2.1,(spec _ _).mpr ⟨a,k,⟨u,c,l,r⟩,rfl⟩⟩
  have mg : M.Map g M.omega M.omega := by
    apply (h.map_via_cells ..).mpr
    constructor
    · intro t ht
      obtain ⟨i,ni,e⟩ := (hg _).mp ht
      obtain ⟨a,k,⟨u,c,l,_⟩,rfl⟩ := (spec _ _).mp e
      exact ⟨_,_,ni,l.2.1,rfl⟩
    · intro i ni
      obtain ⟨a,k,e⟩ := label_total h ni
      refine ⟨k,(gp ..).mpr ⟨a,e⟩,?_⟩
      intro y hy
      obtain ⟨b,t⟩ := (gp ..).mp hy
      exact (label_unique h t e).2
  let form := someQ (someQ (both (labF 3 2 1 0) (neg (.eq 1 4))))
  let v := push M.omega fun _ => M.empty
  have fe : ∀ i, form.holds M.mem (push i v) ↔ ∃ a k, label M i a k ∧ a ≠ M.empty := by
    intro i
    unfold form
    rw [some_ok]
    apply exists_congr
    intro a
    rw [some_ok]
    apply exists_congr
    intro k
    rw [both_ok,lab_ok h _ _ _ _ _ rfl,neg_ok,eq_ok]
    rfl
  obtain ⟨f,mf,ef⟩ := h.characteristic form v
  refine ⟨f,g,mf,mg,?_⟩
  intro i ni
  obtain ⟨a,r⟩ := (gp ..).mp (mg.2 _ ni).2
  refine ⟨a,r,?_⟩
  rw [ef i ni,fe]
  constructor
  · rintro ⟨b,k,l,d⟩
    rw [(label_unique h r l).1]
    exact d
  · exact fun d => ⟨a,_,r,d⟩

theorem projects_iff {p E : M.obj} (hp : real M p) (recE : records M p E) :
    (∃ x, projection M p x) ↔ Path.branch M M.omega E := by
  constructor
  · rintro ⟨_,_,_,_,b,_,mb,trace⟩
    refine ⟨b,mb,?_⟩
    intro n nn
    exact (recE _ _ (mb.2 _ nn).1 (mb.2 _ (h.succ_nat nn)).1).mpr (trace _ nn).1
  · rintro ⟨b,mb,trace⟩
    obtain ⟨f,g,mf,mg,lab⟩ := labels h
    obtain ⟨x,mx,ex⟩ := h.compose mb mf
    obtain ⟨y,my,ey⟩ := h.compose mb mg
    refine ⟨x,hp,mx,y,b,my,mb,?_⟩
    intro n nn
    rw [ex n nn,ey n nn]
    exact ⟨(recE _ _ (mb.2 _ nn).1 (mb.2 _ (h.succ_nat nn)).1).mp (trace _ nn),
      lab _ (mb.2 _ nn).1⟩

theorem empty_iff_code {p : M.obj} (hp : real M p) :
    (¬ ∃ x, projection M p x) ↔ code M p := by
  obtain ⟨E,recE⟩ := h.graph_exists hp
  rw [projects_iff h hp recE,Path.pathless_iff h (fun _ t => t),code_record hp recE]

omit h in
theorem same_real (j : Inner N M) {p : N.obj} (hp : real N p) :
    ((¬ ∃ x, projection M (j.i p) x) ↔ ¬ ∃ x, projection N p x) ∧
    ((¬ ∃ x, projection N p x) → ∃ E G, records N p E ∧ records M (j.i p) (j.i E) ∧
      Rank.ranking N N.omega E G ∧ Rank.ranking M M.omega (j.i E) (j.i G)) := by
  rw [empty_iff_code j.outside ((j.real_iff ..).mpr hp),empty_iff_code j.inside hp,j.code_iff]
  refine ⟨Iff.rfl,?_⟩
  intro v
  obtain ⟨E,e⟩ := j.inside.graph_exists hp
  obtain ⟨G,u⟩ := Rank.ordinal_rank j.inside ((code_record hp e).mp v)
  have r := j.ranking u
  rw [j.omega] at r
  exact ⟨E,G,e,j.records_up hp e,u,r⟩
end Brief824.Tree
