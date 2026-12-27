import TransLive824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {r : Program M} {G y i v j w a b c d e : M.obj}

def apartF (w v t a b c : Nat) := Formula.all (.imp (.mem 0 (w+1))
  (.imp (neg (.eq 0 (a+1))) (.imp (neg (.eq 0 (b+1))) (.imp (neg (.eq 0 (c+1)))
    (Run.F.fetch (v+1) 0 (cell (t+2) 1 0))))))

include h
theorem apartF_ok (s : Nat → M.obj) (n k l m p q : Nat) (u : s n = M.omega)
    (f : regVec M (s k)) (g : regVec M (s l)) :
    (apartF n k l m p q).holds M.mem s ↔ fixedAway M (s k) (s l) (s m) (s p) (s q) := by
  simp only [apartF,all_ok,imp_ok,mem_ok,neg_ok,eq_ok,push,u,fixedAway,nat]
  refine forall_congr' fun i => imp_congr_right fun ni => ?_
  simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app f ni,h.cell_app g ni,Run.F.exists_at]

theorem burn (u : closedRun r y G) (l : line r i ⟨M.one,a,j,i⟩)
    (ni : nat M i) (nj : nat M j) (na : nat M a) (v' : live M G i v) :
    ∃ w, live M G j w ∧ M.app w a = M.empty ∧ ∀ k, nat M k → k ≠ a → M.app w k = M.app v k := by
  let P := fun x _x : M.obj => ∃ w, live M G i w ∧ M.app w a = x ∧ fixedAway M v w a a a
  have p : RelIn M (fun x t => P x.val t.val) := by
    refine rel_by h _ (someQ (both (liveF 4 5 6 0) (both (cell 0 7 2) (apartF 4 8 0 7 7 7))))
      (push M.omega (push G (push i (push a fun _ => v)))) ?_
    intro x t k
    rw [some_ok]
    apply exists_congr
    intro w
    rw [both_ok,live_ok h _ _ _ _ _ rfl]
    refine and_congr_right fun b' => ?_
    rw [both_ok,cell_ok _ h,apartF_ok h _ 4 8 0 7 7 7 rfl v'.1 b'.1]
    exact and_congr (h.cell_app b'.1 na _) Iff.rfl
  have p' : P M.empty (M.app v a) := by
    refine transfer_counter h P p (v'.1.2 _ na).1 ?_
      ⟨v,v',rfl,fun _ _ _ _ _ => rfl⟩
    rintro x _ nx _ ⟨s,t,b',e'⟩
    obtain ⟨w',m,g,z⟩ := dec_pos h u l ni na t nx b'
    exact ⟨w',m,g,fun k nk ne => fun _ _ => (z k nk ne).trans (e' k nk ne ne ne)⟩
  obtain ⟨w',t,z,g⟩ := p'
  exact ⟨w',dec_zero u l nj t z,z,fun k nk ne => g k nk ne ne ne⟩

theorem spread (u : closedRun r y G) (l : line r i ⟨M.one,a,j,d⟩)
    (nj : nat M j) (na : nat M a) (nb : nat M b) (nc : nat M c)
    (v' : live M G i v) (z : M.app v b = M.empty) (s : M.app v c = M.empty)
    (run : ∀ S x y, nat M x → nat M y → live M G i S → M.app S a = M.succ x →
      M.app S b = y → M.app S c = y → ∃ T, live M G i T ∧ M.app T a = x ∧
        M.app T b = M.succ y ∧ M.app T c = M.succ y ∧ fixedAway M S T a b c) :
    ∃ T, live M G j T ∧ M.app T a = M.empty ∧ M.app T b = M.app v a ∧
      M.app T c = M.app v a ∧ fixedAway M v T a b c := by
  let P := fun x y => ∃ w, live M G i w ∧ M.app w a = x ∧ M.app w b = y ∧
    M.app w c = y ∧ fixedAway M v w a b c
  have p : RelIn M (fun x t => P x.val t.val) := by
    refine rel_by h _ (someQ (both (liveF 4 5 6 0) (both (cell 0 7 2)
      (both (cell 0 8 1) (both (cell 0 9 1) (apartF 4 10 0 7 8 9))))))
      (push M.omega (push G (push i (push a (push b (push c fun _ => v)))))) ?_
    intro x t k
    rw [some_ok]
    apply exists_congr
    intro w
    rw [both_ok,live_ok h _ _ _ _ _ rfl]
    refine and_congr_right fun b' => ?_
    rw [both_ok,cell_ok _ h,both_ok,cell_ok _ h,both_ok,cell_ok _ h,
      apartF_ok h _ 4 10 0 7 8 9 rfl v'.1 b'.1]
    exact and_congr (h.cell_app b'.1 na _) (and_congr (h.cell_app b'.1 nb _)
      (and_congr (h.cell_app b'.1 nc _) Iff.rfl))
  have p' : P M.empty (M.app v a) := by
    refine transfer_counter h P p (v'.1.2 _ na).1 ?_
      ⟨v,v',rfl,z,s,fun _ _ _ _ _ => rfl⟩
    rintro x y' nx ny ⟨S,t,d',e',f',g'⟩
    obtain ⟨T,r',i',j',k',l'⟩ := run S x y' nx ny t d' e' f'
    exact ⟨T,r',i',j',k',fun k n A B C => (l' k n A B C).trans (g' k n A B C)⟩
  obtain ⟨w',t,z',g'⟩ := p'
  exact ⟨w',dec_zero u l nj t z',z',g'⟩
end Brief824.Degree
