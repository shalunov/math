import Roster824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Table
open Indexed Syntax Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M) {W b : M.obj}

def request (M : Sets.{u}) (W b : M.obj) (i j : O M) :=
  ∃ a n : O M, idx M a.val n.val i.val ∧
    ∃ q : Program M, named W a.val q ∧ openAt q b W n j
def attempt (w z o d b W i j l op reg yes no : Nat) :=
  someQ (someQ (both (Syntax.index (w+2) 1 0 (j+2))
    (someQ (both (mapGraph 0 (w+3) (d+3)) (both
      (.all (.imp (.mem 0 3) (equiv (cell (W+4) 2 0) (cell 1 0 (o+4)))))
      (Run.F.allSteps (w+3) (z+3) (o+3) (d+3) (b+3) 0 (i+3) 2
        (l+3) (op+3) (reg+3) (yes+3) (no+3)))))))
include h
theorem attempt_ok (s : Nat → M.obj) (w z o d b W i j l op reg yes no : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    (rb : real M (s b)) (ni : nat M (s i)) (nj : nat M (s j))
    (p : program (Run.F.prog (M := M) s l op reg yes no)) :
    (attempt w z o d b W i j l op reg yes no).holds M.mem s ↔
      openAt (Run.F.prog (M := M) s l op reg yes no) (s b) (s W) ⟨_,ni⟩ ⟨_,nj⟩ := by
  simp only [attempt,some_ok,both_ok,openAt]
  refine exists_congr fun m => exists_congr fun v => ?_
  rw [index_ok h (push v (push m s)) (w+2) _ _ _ hw]
  apply and_congr_right
  intro a
  apply exists_congr
  intro y
  rw [mapGraph_ok h]
  simp only [push,hw,hd]
  apply and_congr_right
  intro ry
  apply and_congr
  · simp only [all_ok,imp_ok,equiv_ok,cell_ok _ h,mem_ok,push,ho]
    exact forall_congr' fun k => imp_congr_right fun km =>
      iff_congr Iff.rfl (h.cell_app ry (h.lt_nat a.1 km) _)
  · exact Run.F.all_ok' h (push y (push v (push m s))) (w+3) (z+3) (o+3) (d+3) (b+3) 0
      (i+3) 2 (l+3) (op+3) (reg+3) (yes+3) (no+3) hw hz ho hd rb ry ni p

theorem requests (W : M.obj) (rb : real M b) : RelIn M (request M W b) := by
  -- no,yes,reg,op,l,n,a,j,i,spare,w,z,o,d,b,W
  let s := push M.omega (push M.empty (push M.one (push M.two (push b fun _ => W))))
  let body := both (nameF 10 15 6 4 3 2 1 0) (attempt 10 11 12 13 14 15 5 7 4 3 2 1 0)
  let r := someQ (someQ (both (Syntax.index 5 1 0 3)
    (someQ (someQ (someQ (someQ (someQ body)))))))
  refine rel_by h _ r s ?_
  intro i j x
  let test := fun a n l op reg yes no =>
    body.holds M.mem (push no (push yes (push reg (push op (push l
      (push n (push a (push j.val (push i.val (push x s))))))))))
  have e : ∀ a n, ∀ nn : nat M n, ∀ l op reg yes no,
      test a n l op reg yes no ↔
        named W a (⟨l,op,reg,yes,no⟩ : Program M) ∧
          openAt (⟨l,op,reg,yes,no⟩ : Program M) b W ⟨n,nn⟩ j := by
    intro a n nn l op reg yes no
    let t := push no (push yes (push reg (push op (push l
      (push n (push a (push j.val (push i.val (push x s)))))))))
    unfold test body
    rw [both_ok,name_ok h _ _ _ _ _ _ _ _ _ rfl]
    apply and_congr_right
    intro z
    exact attempt_ok h t 10 11 12 13 14 15 5 7 4 3 2 1 0 rfl rfl rfl rfl rb nn j.property (good z)
  unfold r
  simp only [some_ok,both_ok]
  constructor
  · rintro ⟨a,n,u,l,op,reg,yes,no,t⟩
    rw [index_ok h _ _ _ _ _ rfl] at u
    exact ⟨⟨a,u.1⟩,⟨n,u.2.1⟩,u,⟨l,op,reg,yes,no⟩,(e _ _ u.2.1 _ _ _ _ _).mp t⟩
  · rintro ⟨a,n,u,⟨l,op,reg,yes,no⟩,z⟩
    refine ⟨a.val,n.val,?_,l,op,reg,yes,no,(e _ _ n.property _ _ _ _ _).mpr z⟩
    rw [index_ok h _ _ _ _ _ rfl]
    exact u
end Brief824.Table
