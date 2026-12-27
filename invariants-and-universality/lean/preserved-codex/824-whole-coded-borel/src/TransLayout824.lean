import TransLimit824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
structure Ins (M : Sets.{u}) where
  cmd : M.obj
  reg : M.obj
  yes : M.obj
  no : M.obj

def line (q : Program M) (i : M.obj) (s : Ins M) :=
  M.mem i q.len ∧ M.app q.op i = s.cmd ∧ M.app q.reg i = s.reg ∧
  M.app q.yes i = s.yes ∧ M.app q.no i = s.no

def tmIns (M : Sets.{u}) (s : M.obj → Ins M) :=
  termMap M (fun i => (s i).cmd) ∧ termMap M (fun i => (s i).reg) ∧
  termMap M (fun i => (s i).yes) ∧ termMap M (fun i => (s i).no)
variable {f g v w : M.obj → M.obj} {L R : M.obj → Ins M}
theorem tm_mk (a : termMap M f) (b : termMap M g) (c : termMap M v) (d : termMap M w) :
    tmIns M (fun i => ⟨f i,g i,v i,w i⟩) := ⟨a,b,c,d⟩

include h
theorem tm_choose (u : termMap M f) (a : M.obj) (l : tmIns M L) (r : tmIns M R) :
    tmIns M (fun i => if M.mem (f i) a then L i else R i) := by
  have t (p : Ins M → M.obj) (a' : termMap M (fun i => p (L i)))
      (b' : termMap M (fun i => p (R i))) :
      termMap M (fun i => p (if M.mem (f i) a then L i else R i)) := by
    simp only [apply_ite p]
    exact tm_branch h u a' b' a
  exact ⟨t _ l.1 r.1,t _ l.2.1 r.2.1,t _ l.2.2.1 r.2.2.1,t _ l.2.2.2 r.2.2.2⟩

theorem tm_case (u : termMap M f) (a : M.obj) (l : tmIns M L) (r : tmIns M R) :
    tmIns M (fun i => if f i = a then L i else R i) := by
  have b := tm_choose h u (M.singleton a) l r
  simp only [Sets.singleton,h.pair_spec,or_self] at b
  exact b

theorem tm_total {K : M.obj} (nk : nat M K) (v : termMap M f) :
    ∃ F, M.Map F K M.omega ∧ ∀ i, M.mem i K → M.app F i = f i := by
  obtain ⟨U,t,d⟩ := v
  refine h.tabulate (D := K) (Y := M.omega) (fun i j => j = f i)
    (cell 3 2 0) (fun _ => U) ?_ ?_
  · intro i e j l
    have ni := h.lt_nat nk e
    rw [cell_ok _ h,← d _ ni]
    exact (h.cell_app t ni j).trans eq_comm
  intro i e
  have ni := h.lt_nat nk e
  exact ⟨_,(d i ni ▸ (t.2 _ ni).1 : nat M (f i)),rfl,fun _ r => r⟩

theorem tm_assemble {K : M.obj} (nk : nat M K) (v : tmIns M L) :
    ∃ q : Program M, program q ∧ q.len = K ∧ ∀ i, M.mem i K → line q i (L i) := by
  obtain ⟨O,m,o⟩ := tm_total h nk v.1
  obtain ⟨R',n,r⟩ := tm_total h nk v.2.1
  obtain ⟨Y,k,b⟩ := tm_total h nk v.2.2.1
  obtain ⟨N,l,c⟩ := tm_total h nk v.2.2.2
  exact ⟨⟨K,O,R',Y,N⟩,⟨nk,m,n,k,l⟩,rfl,fun _ i => ⟨i,o _ i,r _ i,b _ i,c _ i⟩⟩

noncomputable def mainPC (p : Program M) (K i : M.obj) :=
  if M.mem i p.len then tagPc h 0 i M.empty else K
noncomputable def subPC (p : Program M) (i j : M.obj) :=
  if M.mem j p.len then tagPc h 6 i j else tagPc h 7 i M.empty

theorem tm_main (p : Program M) {K : M.obj} (nk : nat M K) (u : termMap M f) :
    termMap M (fun x => mainPC h p K (f x)) :=
  tm_branch h u (tagMap h 0 u (tm_const h h.zero_nat)) (tm_const h nk) p.len

theorem tm_sub (p : Program M) (u : termMap M f) (v : termMap M g) :
    termMap M (fun x => subPC h p (f x) (g x)) :=
  tm_branch h v (tagMap h 6 u v) (tagMap h 7 u (tm_const h h.zero_nat)) p.len
end Brief824.Degree
