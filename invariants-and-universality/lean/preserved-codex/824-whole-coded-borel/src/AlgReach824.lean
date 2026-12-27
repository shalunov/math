import AlgTrace824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {n y : M.obj} {q : Program M}

def quietF (v z o w : Nat) := Formula.all (.imp (.mem 0 (w+1))
  (.imp (neg (.eq 0 (z+1))) (.imp (neg (.eq 0 (o+1))) (cell (v+1) 0 (z+1)))))

include h in
theorem quiet_ok (s : Nat → M.obj) (v z o w : Nat) (a : s z = M.empty) (b : s o = M.one)
    (c : s w = M.omega) (m : regVec M (s v)) :
    (quietF v z o w).holds M.mem s ↔ quiet M (s v) := by
  simp only [quietF,all_ok,imp_ok,mem_ok,neg_ok,eq_ok,cell_ok _ h,push,a,b,c,quiet,nat]
  exact forall_congr' fun i => imp_congr_right fun ni => imp_congr Iff.rfl (imp_congr Iff.rfl (h.cell_app m ni _))

def arrivedF (w z o d y n l op reg yes no V i v : Nat) :=
  someQ (both (.mem 0 (w+1)) (Run.F.inc 0 (someQ (someQ
    (both (mapGraph 1 2 (w+4)) (both (mapGraph 0 2 (V+4))
      (both (Run.F.rowsF (w+4) 2 0) (both (Run.F.initial (w+4) (z+4) (n+4) 1 0)
      (both (Run.F.steps (w+4) (z+4) (o+4) (d+4) (y+4) (w+4)
        (l+4) (op+4) (reg+4) (yes+4) (no+4) 3 1 0)
      (both (cell 1 3 (i+4)) (cell 0 3 (v+4))))))))))))

def flightCtx (q : Program M) (y n : M.obj) := push M.omega (push M.empty (push M.one (push M.two (push y (push n (push q.len
    (push q.op (push q.reg (push q.yes (push q.no fun _ => vectors M))))))))))

def flightF := arrivedF 8 9 10 11 12 13 14 15 16 17 18 19 1 0

include h
theorem flight_ok (pr : program q) (ry : real M y) (n i v a b c d e f : M.obj) :
    flightF.holds M.mem
      (push v (push i (push a (push b (push c (push d (push e (push f (flightCtx q y n))))))))) ↔ flight q y n i v := by
  rw [flightF,arrivedF,some_ok]
  let U := push v (push i (push a (push b (push c (push d (push e (push f (flightCtx q y n))))))))
  have form (k : M.obj) (nk : nat M k) (P R : M.obj) :
      let e := push R (push P (push (M.succ k) (push k U)))
      (both (mapGraph 1 2 12) (both (mapGraph 0 2 23)
      (both (Run.F.rowsF 12 2 0) (both (Run.F.initial 12 13 17 1 0)
      (both (Run.F.steps 12 13 14 15 16 12 18 19 20 21 22 3 1 0)
      (both (cell 1 3 5) (cell 0 3 4))))))).holds M.mem e ↔
      M.Map P (M.succ k) M.omega ∧ M.Map R (M.succ k) (vectors M) ∧
      (∀ u, M.mem u (M.succ k) → regVec M (M.app R u)) ∧
      (M.app P M.empty = M.empty ∧ M.app (M.app R M.empty) M.empty = n ∧
        ∀ j, nat M j → j ≠ M.empty → M.app (M.app R M.empty) j = M.empty) ∧
      (∀ u, M.mem u k → M.mem (M.app P u) q.len ∧ step M y q.op q.reg q.yes q.no
        (M.app P u) (M.app R u) (M.app P (M.succ u)) (M.app R (M.succ u))) ∧
      M.app P k = i ∧ M.app R k = v := by
    let e := push R (push P (push (M.succ k) (push k U)))
    dsimp only
    rw [both_ok,mapGraph_ok h,both_ok,mapGraph_ok h]
    refine and_congr_right (fun mp => and_congr_right (fun mr => ?_))
    rw [both_ok,Run.F.rows_ok h e 12 0 rfl 2 (B := vectors M) mr]
    refine and_congr_right (fun l => ?_)
    have last := (h.succ_iff k k).mpr (.inl rfl)
    rw [both_ok,Run.F.init_ok h e 12 13 17 1 0 rfl rfl nk (B := vectors M) mp mr l,
      both_ok,Run.F.steps_ok h e 12 13 14 15 16 12 18 19 20 21 22 3 1 0 rfl rfl rfl rfl ry pr nk
      (B := vectors M) mp mr l,both_ok,cell_ok _ h,cell_ok _ h]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun r => imp_congr_right fun rk =>
      and_congr_right fun il => and_iff_right ((l r ((h.succ_iff ..).mpr (.inr rk))).2 _
        (pr.2.2.1.2 _ il).1).1) (and_congr (h.cell_app mp last i)
          (h.cell_app mr last v)))
  simp only [both_ok,mem_ok,Run.F.inc_ok h _,some_ok] at form ⊢
  constructor
  · rintro ⟨k,nk,P,R,r⟩
    obtain ⟨mp,mr,l,u,v,a',b'⟩ := (form k nk P R).mp r
    exact ⟨k,P,R,nk,mp,mr,l,u,v,a',b'⟩
  · rintro ⟨k,P,R,nk,mp,mr,l,u,v,a',b'⟩
    exact ⟨k,nk,P,R,(form k nk P R).mpr ⟨mp,mr,l,u,v,a',b'⟩⟩

theorem arrived_internal (pr : program q) (ry : real M y) (n i : M.obj) :
    RelIn M (fun a b => reached q y n i a.val b.val) := by
  let s := push i (push M.empty (push M.one (flightCtx q y n)))
  let tailF := both (mapGraph 0 8 8) (both (cell 0 6 3) (both (cell 0 7 2) (quietF 0 6 7 8)))
  refine rel_by h _ (someQ (both (.eq 0 4) (someQ (both flightF tailF)))) s ?_
  intro a b t
  rw [some_ok]
  have u : ∀ j, ∀ v, j = i → (
      (both flightF tailF).holds M.mem
      (push v (push j (push b.val (push a.val (push t s))))) ↔
        flight q y n i v ∧ regVec M v ∧ M.app v M.empty = a.val ∧ M.app v M.one = b.val ∧ quiet M v) := by
    rintro _ v rfl
    unfold tailF s
    rw [both_ok,flight_ok h pr ry,both_ok,mapGraph_ok h]
    refine and_congr Iff.rfl (and_congr_right fun m => ?_)
    rw [both_ok,cell_ok _ h,both_ok,cell_ok _ h,quiet_ok h _ 0 6 7 8 rfl rfl rfl m]
    exact and_congr (h.cell_app m h.zero_nat _) (and_congr
      (h.cell_app m (h.succ_nat h.zero_nat) _) Iff.rfl)
  constructor
  · rintro ⟨j,c⟩
    rw [both_ok,eq_ok,some_ok] at c
    obtain ⟨eq,v,w⟩ := c
    exact ⟨v,(u j v eq).mp w⟩
  · rintro ⟨v,w⟩
    exact ⟨i,(both_ok ..).mpr ⟨rfl,(some_ok ..).mpr ⟨v,(u i v rfl).mpr w⟩⟩⟩
end Brief824.Degree
