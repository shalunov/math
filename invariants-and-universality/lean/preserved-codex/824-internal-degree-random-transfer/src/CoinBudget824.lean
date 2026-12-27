import CoinClasses824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def budget (M : Sets.{u}) (k K : M.obj) :=
  regVec M K ∧ M.app K M.empty = k ∧
   ∀ i, nat M i → M.app K (M.succ i) = M.succ (M.app K i)
include h
theorem budget_exists {k : M.obj} (nk : nat M k) : ∃ K, budget M k K := by
  obtain ⟨E,r⟩ := rel_by h (fun i j => j.val = M.succ i.val)
    (Path.F.inc 1 0) (fun _ => M.empty) (fun _ _ _ => Path.F.inc_ok h _ _ _)
  have e (x) (nx : nat M x) : Path.least M M.omega E x (M.succ x) := by
    refine ⟨h.succ_nat nx,(r ⟨x,nx⟩ ⟨_,h.succ_nat nx⟩).mpr rfl,?_⟩
    rintro t b ⟨nt,c⟩
    exact h.no_loop _ ((show t = M.succ x from (r ⟨x,nx⟩ ⟨t,nt⟩).mp c) ▸ b)
  obtain ⟨G,u,v,_⟩ := Path.closure h (E := E) (S := M.omega) (fun _ => id) nk
  have zero : ∀ y, M.atPair G M.empty y → y = k := by
    intro y a
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,_,_,_,_,b⟩ := Path.every_step h u (v _ _ a).2.2 (fun q => ne q.2)
    exact h.empty_spec i (b ▸ (h.succ_iff ..).mpr (.inl rfl))
  have tot : ∀ i, nat M i → ∃ x, nat M x ∧ M.atPair G i x ∧ ∀ y, M.atPair G i y → y = x := by
    refine h.omega_induction _ (someQ (both (.mem 0 2) (both (cell 3 1 0)
      (.all (.imp (cell 4 2 0) (.eq 0 1)))))) (push M.omega fun _ => G) ?_ ⟨k,nk,u.1,zero⟩ ?_
    · intro _
      simp only [some_ok,both_ok,mem_ok,cell_ok _ h,all_ok,imp_ok,eq_ok,push,nat]
    intro i ni a
    obtain ⟨x,nx,b,t⟩ := a
    refine ⟨_,h.succ_nat nx,u.2 _ _ _ ni b (e _ nx),?_⟩
    intro y l
    obtain ⟨j,z,nj,g,c,d⟩ := Path.every_step h u (v _ _ l).2.2
      (fun eq => h.empty_spec i (eq.1 ▸ (h.succ_iff ..).mpr (.inl rfl)))
    obtain rfl := Path.succ_inj h nj ni d
    obtain rfl := t z g
    exact (r ⟨_,nx⟩ ⟨_,c.1⟩).mp c.2.1
  obtain ⟨K,m,d⟩ := h.tabulate (D := M.omega) (Y := M.omega) (M.atPair G)
    (cell 3 2 0) (fun _ => G) (fun _ _ _ _ => cell_ok _ h ..) tot
  refine ⟨K,m,zero _ (d _ h.zero_nat),?_⟩
  intro i ni
  obtain ⟨_,_,_,f⟩ := tot _ (h.succ_nat ni)
  exact (f _ (d _ (h.succ_nat ni))).trans (f _ (u.2 _ _ _ ni (d _ ni) (e _ (m.2 i ni).1))).symm
end Brief824.Degree
