import TraceSyntax824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
open IU16410
namespace Brief824.Run.F
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M) (s : Nat → M.obj)

def full (w z o d b y n m l op reg yes no k K pc R B : Nat) :=
  both (mapGraph pc K w) (both (mapGraph R K B)
    (both (rowsF w K R) (both (initial w z n pc R)
      (both (steps w z o d y m l op reg yes no k pc R) (halt z b l n k pc R)))))

def allSteps (w z o d b y n m l op reg yes no : Nat) :=
  someQ (both (.mem 0 (w+1)) (inc 0 (someQ (someQ (someQ
    (full (w+5) (z+5) (o+5) (d+5) (b+5) (y+5) (n+5) (m+5)
      (l+5) (op+5) (reg+5) (yes+5) (no+5) 4 3 2 1 0))))))

def prog (s : Nat → M.obj) (l op reg yes no : Nat) : Program M :=
  ⟨s l,s op,s reg,s yes,s no⟩

include h
theorem full_ok (w z o d b y n m l op reg yes no k K pc R B : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    (rb : real M (s b)) (ry : real M (s y)) (nn : nat M (s n))
    (pr : Oracle.tables M (s l) (s op) (s reg) (s yes) (s no))
    (nk : nat M (s k)) (sk : s K = M.succ (s k)) :
    (full w z o d b y n m l op reg yes no k K pc R B).holds M.mem s ↔
    M.Map (s pc) (M.succ (s k)) M.omega ∧ M.Map (s R) (M.succ (s k)) (s B) ∧
    Oracle.trace M (s b) (s y) (s l) (s op) (s reg) (s yes) (s no) (s n) (s k) (s pc) (s R) ∧
      safe (prog (M := M) s l op reg yes no) (s k) (s pc) (s R) (s m) := by
  unfold full
  simp only [both_ok,mapGraph_ok h _,hw,sk]
  apply and_congr_right
  intro mp
  apply and_congr_right
  intro mr
  have mR : M.Map (s R) (s K) (s B) := sk.symm ▸ mr
  rw [rows_ok h s w R hw K mR,sk]
  constructor
  · rintro ⟨rows,a,c,t⟩
    obtain ⟨x,q,v⟩ := (init_ok h s _ _ _ _ _ hw hz nk mp mr rows).mp a
    have f := (steps_ok h s _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hz ho hd ry pr nk mp mr rows).mp c
    have e := (halt_ok h s _ _ _ _ _ _ _ hz rb nn nk mp mr rows).mp t
    exact ⟨⟨rows,x,q,v,fun i u => ⟨(f i u).1,(f i u).2.2⟩,e⟩,fun i u => (f i u).2.1⟩
  · rintro ⟨⟨rows,x,q,v,d',t⟩,u⟩
    exact ⟨rows,(init_ok h s _ _ _ _ _ hw hz nk mp mr rows).mpr ⟨x,q,v⟩,
      (steps_ok h s _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hz ho hd ry pr nk mp mr rows).mpr
        (fun i r => ⟨(d' _ r).1,u _ r,(d' _ r).2⟩),
      (halt_ok h s _ _ _ _ _ _ _ hz rb nn nk mp mr rows).mpr t⟩

theorem all_ok' (w z o d b y n m l op reg yes no : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    (rb : real M (s b)) (ry : real M (s y)) (nn : nat M (s n))
    (pr : Oracle.tables M (s l) (s op) (s reg) (s yes) (s no)) :
    (allSteps w z o d b y n m l op reg yes no).holds M.mem s ↔
    stopped (prog (M := M) s l op reg yes no) (s b) (s y) (s n) (s m) := by
  unfold allSteps stopped
  rw [some_ok]
  apply exists_congr
  intro k
  rw [both_ok,mem_ok,inc_ok h]
  simp only [push,hw,some_ok]
  have f := fun pc R B nk => full_ok h (push B (push R (push pc (push (M.succ k) (push k s)))))
    (w+5) (z+5) (o+5) (d+5) (b+5) (y+5) (n+5) (m+5) (l+5) (op+5) (reg+5) (yes+5)
    (no+5) 4 3 2 1 0 hw hz ho hd rb ry nn pr nk rfl
  constructor
  · rintro ⟨nk,pc,R,B,t⟩
    exact ⟨pc,R,B,nk,(f pc R B nk).mp t⟩
  · rintro ⟨pc,R,B,nk,t⟩
    exact ⟨nk,pc,R,B,(f pc R B nk).mpr t⟩
end Brief824.Run.F
