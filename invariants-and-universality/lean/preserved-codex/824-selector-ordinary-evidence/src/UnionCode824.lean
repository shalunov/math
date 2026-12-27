import Wiring824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.UnionCode
open Indexed
universe u
variable {M : Sets.{u}}
/-- Countably many expressions, each a countable union of bit cylinders,
earlier expressions or their complements. Addresses and output selection
are arbitrary. The tables are coded together by one real. -/
structure Lists (M : Sets.{u}) where
  X : Wire M
  Y : Wire M
  pos : Wire M
  neg : Wire M
  out : Wire M

def deps (L : Lists M) : Wire M := fun i j => L.pos i j ∨ L.neg i j
def functional (R : Wire M) := ∀ i, ∃ j, R i j ∧ ∀ l, R i l → l = j
def valid (L : Lists M) := WF M (deps L) ∧ functional L.out
def stored (L : Lists M) :=
  RelIn M L.X ∧ RelIn M L.Y ∧ RelIn M L.pos ∧ RelIn M L.neg ∧ RelIn M L.out
def onBit (M : Sets.{u}) (x : M.obj) (i : O M) := M.app x i.val = M.one

def clause (L : Lists M) (x y : M.obj) (s : O M → Prop) (i : O M) :=
  (∃ k, L.X i k ∧ onBit M x k) ∨ (∃ k, L.Y i k ∧ onBit M y k) ∨
    (∃ j, L.pos i j ∧ s j) ∨ (∃ j, L.neg i j ∧ ¬ s j)
def solves (L : Lists M) (x y V : M.obj) :=
  M.sub V M.omega ∧ ∀ i, Holds M V i ↔ clause L x y (Holds M V) i
def accepts (L : Lists M) (x y : M.obj) (k : O M) :=
  ∃ V, solves L x y V ∧ ∃ i, L.out k i ∧ Holds M V i

variable (h : ZF M)
def rows (p : M.obj) (a : O M) : Wire M :=
  fun i j => edge M p (pair h a i).val j.val
def decode (p : M.obj) : Lists M :=
  ⟨rows h p (zero h),rows h p (one h),rows h p (two h),rows h p (three h),rows h p (four h)⟩
def ordinary (p : M.obj) := real M p ∧ valid (decode h p)

open Syntax
theorem rows_stored {p : M.obj} (rp : real M p) (a : O M) : RelIn M (rows h p a) := by
  obtain ⟨E,e⟩ := h.graph_exists rp
  refine rel_by h _ (someQ (both (Syntax.index 4 5 2 0) (cell 6 0 1)))
    (push M.omega (push a.val fun _ => E)) ?_
  intro x y t
  unfold rows
  rw [some_ok,← e _ _ (pair h a x).property y.property]
  constructor
  · rintro ⟨k,u⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,cell_ok _ h] at u
    have eq : k = (pair h a x).val := Address.index_unique h u.1 (Indexed.index h a x)
    rw [← eq]
    exact u.2
  · intro u
    refine ⟨(pair h a x).val,?_⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,cell_ok _ h]
    exact ⟨Indexed.index h a x,u⟩

theorem stored_decode {p : M.obj} (rp : real M p) : stored (decode h p) :=
  ⟨rows_stored h rp _,rows_stored h rp _,rows_stored h rp _,rows_stored h rp _,rows_stored h rp _⟩

def taggedRow (a : O M) (P : Wire M) : Wire M := fun i j => ∃ k, i = pair h a k ∧ P k j
theorem taggedRow_iff (a b i j : O M) (P : Wire M) :
    taggedRow h a P (pair h b i) j ↔ b = a ∧ P i j := by
  constructor
  · rintro ⟨k,u,f⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp u
    exact ⟨rfl,f⟩
  · rintro ⟨rfl,p⟩
    exact ⟨_,rfl,p⟩

theorem encode {L : Lists M} (s : stored L) : ∃ p, real M p ∧ decode h p = L := by
  obtain ⟨sx,sy,sp,sn,sr⟩ := s
  let A := taggedRow h (zero h) L.X
  let B := taggedRow h (one h) L.Y
  let C := taggedRow h (two h) L.pos
  let D := taggedRow h (three h) L.neg
  let F := taggedRow h (four h) L.out
  have existsG : RelIn M (fun i j => A i j ∨ B i j ∨ C i j ∨ D i j ∨ F i j) :=
    union h (tag h _ sx) (union h (tag h _ sy) (union h (tag h _ sp)
      (union h (tag h _ sn) (tag h _ sr))))
  obtain ⟨E,e⟩ := existsG
  obtain ⟨p,rp,recE⟩ := h.encode E
  have u : ∀ a i j : O M, rows h p a i j ↔
      (a = zero h ∧ L.X i j) ∨ (a = one h ∧ L.Y i j) ∨
      (a = two h ∧ L.pos i j) ∨ (a = three h ∧ L.neg i j) ∨ (a = four h ∧ L.out i j) := by
    intro a i j
    unfold rows
    rw [← recE _ _ (pair h a i).property j.property]
    exact (e _ _).trans (by simp only [A,B,C,D,F,taggedRow_iff])
  obtain ⟨a,b,c,d,e',f,g,i,j,k⟩ := numbers h
  have x : rows h p (zero h) = L.X := by
    funext m n
    exact propext ((u _ _ _).trans (by grind))
  have y : rows h p (one h) = L.Y := by
    funext m n
    exact propext ((u _ _ _).trans (by grind))
  have pos : rows h p (two h) = L.pos := by
    funext m n
    exact propext ((u _ _ _).trans (by grind))
  have neg' : rows h p (three h) = L.neg := by
    funext m n
    exact propext ((u _ _ _).trans (by grind))
  have out : rows h p (four h) = L.out := by
    funext m n
    exact propext ((u _ _ _).trans (by grind))
  exact ⟨p,rp,by rw [decode,x,y,pos,neg',out]⟩

include h in
theorem unique {L : Lists M} {x y V W : M.obj} (validL : valid L)
    (wv : solves L x y V) (ww : solves L x y W) : V = W := by
  obtain ⟨S,hs⟩ := h.separation (neg (equiv (.mem 0 1) (.mem 0 2)))
    (push V (fun _ => W)) M.omega
  have diff : ∀ i : O M, Holds M S i ↔ ¬ (Holds M V i ↔ Holds M W i) := by
    intro i
    unfold Holds
    rw [hs,neg_ok,equiv_ok,mem_ok,mem_ok]
    exact and_iff_right i.property
  by_cases u : S = M.empty
  · apply h.ext
    intro i
    have all : nat M i → (M.mem i V ↔ M.mem i W) := by
      intro ni
      exact Classical.byContradiction fun no => h.ne_empty ((diff ⟨i,ni⟩).mpr no) u
    exact ⟨fun e => (all (wv.1 _ e)).mp e,fun e => (all (ww.1 _ e)).mpr e⟩
  obtain ⟨i,si,m⟩ := validL.1 S (fun _ t => ((hs _).mp t).1) u
  have loc : ∀ j, deps L i j → (Holds M V j ↔ Holds M W j) :=
    fun j e => Classical.byContradiction fun n => m j ((diff j).mpr n) e
  apply False.elim
  apply (diff i).mp si
  rw [wv.2,ww.2,clause,clause]
  apply or_congr_right
  apply or_congr_right
  exact or_congr
    (exists_congr fun j => and_congr_right fun e => loc j (.inl e))
    (exists_congr fun j => and_congr_right fun e => not_congr (loc j (.inr e)))
end Brief824.UnionCode
