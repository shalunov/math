import RunFormula824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Run
open Syntax Indexed
universe u v
variable {M : Sets.{u}} (h : ZF M) {q : Program M} {b : M.obj}

include h
theorem open_table (p : program q) (rb : real M b) (W : M.obj) :
    RelIn M (openAt q b W) := by
  -- y,v,m,address,input,spare,omega,0,1,2,b,W,len,op,reg,yes,no
  let s := push M.omega (push M.empty (push M.one (push M.two (push b (push W
    (push q.len (push q.op (push q.reg (push q.yes fun _ => q.no)))))))))
  let r := someQ (someQ (both (Syntax.index 5 1 0 2)
    (someQ (both (mapGraph 0 6 9) (both
      (.all (.imp (.mem 0 3) (equiv (cell 12 2 0) (cell 1 0 9))))
      (F.allSteps 6 7 8 9 10 0 4 2 12 13 14 15 16))))))
  refine rel_by h _ r s ?_
  intro i j z
  unfold r openAt
  simp only [some_ok,both_ok]
  apply exists_congr
  intro m
  apply exists_congr
  intro v
  rw [index_ok h _ _ _ _ _ rfl]
  apply and_congr_right
  intro a
  apply exists_congr
  intro y
  rw [mapGraph_ok h]
  apply and_congr_right
  intro ry
  change real M y at ry
  apply and_congr
  · simp only [all_ok,imp_ok,equiv_ok,cell_ok _ h,mem_ok,push,s]
    exact forall_congr' fun k => imp_congr_right fun km =>
      iff_congr Iff.rfl (h.cell_app ry (h.lt_nat a.1 km) _)
  · let t := push y (push v (push m (push j.val (push i.val (push z s)))))
    exact F.all_ok' h t 6 7 8 9 10 0 4 2 12 13 14 15 16 rfl rfl rfl rfl rb ry i.property p
end Brief824.Run
