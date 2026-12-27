import OracleOpen824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Run.F
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M) (s : Nat → M.obj)

def fetch (g i : Nat) (q : Formula) : Formula :=
  someQ (both (cell (g+1) (i+1) 0) q)
def inc (i : Nat) (q : Formula) : Formula :=
  someQ (both (Path.F.inc (i+1) 0) q)
theorem exists_at {α : Type u} (x : α) (P : α → Prop) : (∃ y, x = y ∧ P y) ↔ P x := by
  constructor
  · rintro ⟨_,rfl,q⟩
    exact q
  · exact fun q => ⟨x,rfl,q⟩
include h
theorem fetch_ok (g i : Nat) (q : Formula) {X Y : M.obj}
    (m : M.Map (s g) X Y) (d : M.mem (s i) X) :
    (fetch g i q).holds M.mem s ↔ q.holds M.mem (push (M.app (s g) (s i)) s) := by
  unfold fetch
  simp only [some_ok,both_ok,cell_ok _ h,push,h.cell_app m d,exists_at]
theorem inc_ok (i : Nat) (q : Formula) :
    (inc i q).holds M.mem s ↔ q.holds M.mem (push (M.succ (s i)) s) := by
  simp only [inc,some_ok,both_ok,Path.F.inc_ok h _,push,exists_eq_left]

def delta (w z o d y m u a b c v t j S T : Nat) : Formula :=
  both (.mem v m)
    (both (.all (.imp (.mem 0 (w+1)) (.imp (neg (.eq 0 (a+1)))
      (fetch (S+1) 0 (cell (T+2) 1 0)))))
    (either (both (.eq u z) (both (.eq j b) (Path.F.inc v t)))
    (either (both (.eq u o) (either
      (both (.eq v z) (both (.eq j b) (.eq t v)))
      (both (Path.F.inc t v) (.eq j c))))
      (both (neg (.mem u d)) (both (.eq t v) (either
        (both (cell y v o) (.eq j b)) (both (cell y v z) (.eq j c))))))))

def transition (w z o d y m op reg yes no i S j T : Nat) : Formula :=
  fetch op i (fetch (reg+1) (i+1) (fetch (yes+2) (i+2) (fetch (no+3) (i+3)
    (fetch (S+4) 2 (fetch (T+5) 3
      (delta (w+6) (z+6) (o+6) (d+6) (y+6) (m+6) 5 4 3 2 1 0 (j+6) (S+6) (T+6)))))))

theorem transition_ok (w z o d y m op reg yes no i S j T : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    {l : M.obj} (ry : real M (s y))
    (pr : Oracle.tables M l (s op) (s reg) (s yes) (s no)) (il : M.mem (s i) l)
    (rs : regVec M (s S)) (rt : regVec M (s T)) :
    (transition w z o d y m op reg yes no i S j T).holds M.mem s ↔
      M.mem (M.app (s S) (M.app (s reg) (s i))) (s m) ∧
      step M (s y) (s op) (s reg) (s yes) (s no) (s i) (s S) (s j) (s T) := by
  have a := (pr.2.2.1.2 _ il).1
  have v := (rs.2 _ a).1
  unfold transition
  simp only [fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app pr.2.1 il,
    h.cell_app pr.2.2.1 il,h.cell_app pr.2.2.2.1 il,h.cell_app pr.2.2.2.2 il,
    h.cell_app rs a,h.cell_app rt a,exists_at]
  simp only [delta,both_ok,mem_ok,all_ok,imp_ok,neg_ok,eq_ok,either_ok,
    Path.F.inc_ok h _,cell_ok _ h,push,hw,hz,ho,hd,h.cell_app ry v,step]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro nk
  apply imp_congr Iff.rfl
  simp only [fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app rs nk,h.cell_app rt nk,exists_at]
end Brief824.Run.F
