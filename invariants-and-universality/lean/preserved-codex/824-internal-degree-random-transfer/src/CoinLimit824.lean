import CoinBranch824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {U X F i : M.obj}
include h
theorem later_word (m : M.Map F M.omega X) (g : ∀ k, nat M k → grows M (M.app F k) (M.app F (M.succ k)))
    : ∀ k, nat M k → M.mem i k → M.sub (M.app F i) (M.app F k) := by
  refine inductionNat h (fun k => M.mem i k → M.sub (M.app F i) (M.app F k))
    (.imp (.mem 1 0) (someQ (both (cell 3 1 0) (subF 4 0)))) (push i (push F fun _ => M.app F i))
    ?_ (fun t => False.elim (h.empty_spec _ t)) ?_
  · intro k nk
    simp only [imp_ok,mem_ok,some_ok,both_ok,cell_ok _ h,push,h.cell_app m nk,subF,all_ok,exists_eq_left']
    rfl
  · intro k nk t b
    refine fun x u => (g k nk).1 x ?_
    rcases (h.succ_iff ..).mp b with e|e
    · exact e ▸ u
    · exact t e x u

theorem longer {x y n l : M.obj} (a : M.Map x n M.two) (b : M.Map y l M.two)
    (nn : nat M n) (nl : nat M l) (v : grows M x y) : M.mem n l := by
  have sub (i) (e : M.mem i n) := (h.fmap b (v.1 _ (a.2 _ e).2)).1
  rcases h.omega_ord.2.2 _ _ nn nl with rfl|e|e
  · exact False.elim (v.2 (h.graph_ext a b fun i p => (h.fmap b (v.1 _ (a.2 _ p).2)).2.symm))
  · exact e
  · exact False.elim (h.no_loop _ (sub _ e))

theorem branch_high (a : treeNodes M U X) (m : M.Map F M.omega X)
    (g : ∀ k, nat M k → grows M (M.app F k) (M.app F (M.succ k))) :
    ∀ i, nat M i → ∃ y, M.atPair (M.app F (M.succ i)) i y := by
  let p := someQ (someQ (both (Path.F.inc 2 1) (both (cell 3 1 0) (someQ (cell 1 3 0)))))
  refine inductionNat h _ p (fun _ => F) ?_ ?_ ?_
  · intro i ni
    simp only [p,some_ok,both_ok,Path.F.inc_ok h _,cell_ok _ h,push]
    constructor
    · rintro ⟨_,_,rfl,v,w⟩
      rw [(h.fmap m v).2]
      exact w
    · exact fun w => ⟨_,_,rfl,(m.2 _ (h.succ_nat ni)).2,w⟩
  · obtain ⟨n,nn,r⟩ := ((a _).mp (m.2 _ h.zero_nat).1).1
    obtain ⟨l,nl,t⟩ := ((a _).mp (m.2 _ (h.succ_nat h.zero_nat)).1).1
    have s := longer h r t nn nl (g _ h.zero_nat)
    have z : M.mem M.empty l := by
      rcases (h.succ_iff ..).mp (h.zero_le nn) with e|e
      · exact e.symm ▸ s
      · exact Address.lt_trans h nl e s
    exact ⟨_,(t.2 _ z).2⟩
  · rintro i ni ⟨y,b⟩
    have si := h.succ_nat ni
    obtain ⟨n,nn,r⟩ := ((a _).mp (m.2 _ si).1).1
    obtain ⟨l,nl,t⟩ := ((a _).mp (m.2 _ (h.succ_nat si)).1).1
    have s := longer h r t nn nl (g _ si)
    have v := (h.step_le nn ni).mpr (h.fmap r b).1
    have z : M.mem (M.succ i) l := by
      rcases (h.succ_iff ..).mp v with e|e
      · exact e.symm ▸ s
      · exact Address.lt_trans h nl e s
    exact ⟨_,(t.2 _ z).2⟩

theorem branch_limit (a : treeNodes M U X) (m : M.Map F M.omega X)
    (g : ∀ k, nat M k → grows M (M.app F k) (M.app F (M.succ k))) :
    ∃ x, real M x ∧ ∀ i, nat M i → M.sub (M.app F i) x := by
  obtain ⟨x,r,v⟩ := h.characteristic (someQ (someQ (both (cell 3 1 0) (cell 0 2 4))))
    (push F fun _ => M.one)
  refine ⟨x,r,?_⟩
  intro i ni
  obtain ⟨n,nn,t⟩ := ((a _).mp (m.2 _ ni).1).1
  apply sub_of_prefix t r (fun _ e => h.lt_nat nn e)
  intro l ln
  have nl := h.lt_nat nn ln
  refine h.bit_present (r.2 _ nl).1 (t.2 _ ln).1 ?_
  rw [v l nl]
  simp only [some_ok,both_ok,cell_ok _ h,push]
  constructor
  · rintro ⟨j,_,b,u⟩
    obtain ⟨nj,rfl⟩ := h.fmap m b
    rcases h.omega_ord.2.2 _ _ ni nj with rfl|e|e
    · exact (h.fmap t u).2
    · obtain ⟨_,_,s⟩ := ((a _).mp (m.2 _ nj).1).1
      have q := later_word h m g _ nj e
      exact (h.fmap s (q _ (t.2 _ ln).2)).2.symm.trans (h.fmap s u).2
    · exact (h.fmap t (later_word h m g _ ni e _ u)).2
  · exact fun b => ⟨_,_,(m.2 _ ni).2,(h.cell_app t ln _).mpr b⟩
end Brief824.Degree
