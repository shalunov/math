import OracleSyntax824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Run.F
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M) (s : Nat → M.obj)
def steps (w z o d y m l op reg yes no k pc R : Nat) : Formula :=
  .all (.imp (.mem 0 (k+1)) (fetch (pc+1) 0 (both (.mem 0 (l+2))
    (fetch (R+2) 1 (inc 2 (fetch (pc+4) 0 (fetch (R+5) 1
      (transition (w+6) (z+6) (o+6) (d+6) (y+6) (m+6) (op+6) (reg+6)
        (yes+6) (no+6) 4 3 1 0))))))))

include h
theorem steps_ok (w z o d y m l op reg yes no k pc R : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    {B : M.obj} (ry : real M (s y))
    (pr : Oracle.tables M (s l) (s op) (s reg) (s yes) (s no))
    (nk : nat M (s k)) (mp : M.Map (s pc) (M.succ (s k)) M.omega)
    (mr : M.Map (s R) (M.succ (s k)) B)
    (rows : ∀ i, M.mem i (M.succ (s k)) → regVec M (M.app (s R) i)) :
    (steps w z o d y m l op reg yes no k pc R).holds M.mem s ↔
    ∀ i, M.mem i (s k) → M.mem (M.app (s pc) i) (s l) ∧
      M.mem (M.app (M.app (s R) i) (M.app (s reg) (M.app (s pc) i))) (s m) ∧
      step M (s y) (s op) (s reg) (s yes) (s no) (M.app (s pc) i) (M.app (s R) i)
        (M.app (s pc) (M.succ i)) (M.app (s R) (M.succ i)) := by
  rw [steps,all_ok]
  apply forall_congr'
  intro i
  rw [imp_ok,mem_ok]
  apply imp_congr_right
  intro ik
  change M.mem i (s k) at ik
  have a := (h.succ_iff ..).mpr (.inr ik)
  have b := (h.step_le nk (h.lt_nat nk ik)).mpr ik
  simp only [fetch,inc,both_ok,some_ok,cell_ok _ h,Path.F.inc_ok h _,mem_ok,push,
    h.cell_app mp a,h.cell_app mr a,h.cell_app mp b,h.cell_app mr b,exists_eq_left,exists_at]
  apply and_congr_right
  intro il
  let t := push (M.app (s R) (M.succ i)) (push (M.app (s pc) (M.succ i))
    (push (M.succ i) (push (M.app (s R) i) (push (M.app (s pc) i) (push i s)))))
  exact transition_ok h t (w+6) (z+6) (o+6) (d+6) (y+6) (m+6) (op+6) (reg+6)
    (yes+6) (no+6) 4 3 1 0 hw hz ho hd ry pr il (rows _ a) (rows _ b)

def rowsF (w K R : Nat) : Formula :=
  .all (.imp (.mem 0 (K+1)) (fetch (R+1) 0 (mapGraph 0 (w+2) (w+2))))
def initial (w z n pc R : Nat) : Formula :=
  both (cell pc z z) (fetch R z (both (cell 0 (z+1) (n+1))
    (.all (.imp (.mem 0 (w+2)) (.imp (neg (.eq 0 (z+2))) (cell 1 0 (z+2)))))))
def halt (z b l n k pc R : Nat) : Formula :=
  both (fetch pc k (neg (.mem 0 (l+1))))
    (fetch R k (fetch 0 (z+1) (cell (b+2) (n+2) 0)))

theorem rows_ok (w R : Nat) (hw : s w = M.omega) (K : Nat)
    {B : M.obj} (mr : M.Map (s R) (s K) B) :
    (rowsF w K R).holds M.mem s ↔ ∀ i, M.mem i (s K) → regVec M (M.app (s R) i) := by
  simp only [rowsF,all_ok,imp_ok,mem_ok,push]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro ik
  simp only [fetch,some_ok,both_ok,cell_ok _ h,mapGraph_ok h _,push,h.cell_app mr ik,hw,
    exists_at,regVec]

theorem init_ok (w z n pc R : Nat) (hw : s w = M.omega) (hz : s z = M.empty)
    {B k : M.obj} (nk : nat M k) (mp : M.Map (s pc) (M.succ k) M.omega)
    (mr : M.Map (s R) (M.succ k) B)
    (rows : ∀ i, M.mem i (M.succ k) → regVec M (M.app (s R) i)) :
    (initial w z n pc R).holds M.mem s ↔
      M.app (s pc) M.empty = M.empty ∧ M.app (M.app (s R) M.empty) M.empty = s n ∧
      ∀ a, nat M a → a ≠ M.empty → M.app (M.app (s R) M.empty) a = M.empty := by
  have e := h.zero_le nk
  have a := rows _ e
  simp only [initial,fetch,some_ok,both_ok,cell_ok _ h,all_ok,imp_ok,mem_ok,neg_ok,
    eq_ok,push,hw,hz,h.cell_app mp e,h.cell_app mr e,h.cell_app a h.zero_nat,exists_at]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ =>
    imp_congr_right fun x => imp_congr Iff.rfl (h.cell_app a x _)))

theorem halt_ok (z b l n k pc R : Nat) (hz : s z = M.empty)
    {B : M.obj} (rb : real M (s b)) (nn : nat M (s n)) (_nk : nat M (s k))
    (mp : M.Map (s pc) (M.succ (s k)) M.omega)
    (mr : M.Map (s R) (M.succ (s k)) B)
    (rows : ∀ i, M.mem i (M.succ (s k)) → regVec M (M.app (s R) i)) :
    (halt z b l n k pc R).holds M.mem s ↔
      ¬ M.mem (M.app (s pc) (s k)) (s l) ∧
      M.app (M.app (s R) (s k)) M.empty = M.app (s b) (s n) := by
  have e := (h.succ_iff (s k) (s k)).mpr (.inl rfl)
  simp only [halt,fetch,some_ok,both_ok,cell_ok _ h,mem_ok,neg_ok,push,hz,h.cell_app mp e,
    h.cell_app mr e,h.cell_app (rows _ e) h.zero_nat,h.cell_app rb nn,exists_at]
  exact and_congr Iff.rfl eq_comm
end Brief824.Run.F
