import Pigeon824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
open IU16410
namespace Brief824.Address
universe u
variable {M : Sets.{u}} (h : ZF M)
open Syntax
include h

theorem col_block {i k : M.obj} (a : idx M i i k) :
    ∀ x, nat M x → M.mem x (M.succ i) → ∃ l, idx M x (M.succ i) l := by
  have hi := a.1
  have si := h.succ_nat hi
  let q : Formula := .imp (.mem 0 1) (someQ (index 3 1 2 0))
  refine h.omega_induction _ q (push (M.succ i) fun _ => M.omega) ?_
    (fun _ => ⟨_,advance h a h.zero_nat si (fun _ _ => diagonal h hi)⟩) ?_
  · intro x
    rw [show q = Formula.imp _ _ from rfl,imp_ok,mem_ok,some_ok]
    apply imp_congr_right
    intro _
    apply exists_congr
    intro l
    exact index_ok h _ 3 1 2 0 rfl
  intro x hx ih e
  have xi := (h.step_le hi hx).mp e
  have xs := (h.succ_iff ..).mpr (.inr xi)
  obtain ⟨l,u⟩ := ih xs
  refine ⟨_,advance h u (h.succ_nat hx) si ?_⟩
  intro c d hc hd
  rw [col h (h.succ_nat hx) si hc hd e,col h hx si hc hd xs,h.succ_iff x c]
  grind

theorem row_block {i k : M.obj} (a : idx M i i k) :
    ∀ y, nat M y → M.mem y (M.succ (M.succ i)) → ∃ l, idx M (M.succ i) y l := by
  have hi := a.1
  have si := h.succ_nat hi
  have ist := (h.succ_iff i i).mpr (.inl rfl)
  obtain ⟨n,d⟩ := col_block h a i hi ist
  have base : idx M (M.succ i) M.empty (M.succ n) := by
    apply advance h d si h.zero_nat
    intro x y hx hy
    have niz := ((h.succ_iff ..).mp (h.zero_le si)).imp Eq.symm id
    rw [row h si hx hy niz,col h hi si hx hy ist,h.succ_iff i x]
    have z := h.empty_spec y
    grind
  let q : Formula := .imp (.mem 0 1) (someQ (index 4 3 1 0))
  refine h.omega_induction _ q (push (M.succ (M.succ i)) (push (M.succ i) fun _ => M.omega))
    ?_ (fun _ => ⟨_,base⟩) ?_
  · intro y
    unfold q
    rw [imp_ok,mem_ok,some_ok]
    apply imp_congr_right
    intro _
    apply exists_congr
    intro l
    exact index_ok h _ 4 3 1 0 rfl
  intro y hy ih e
  have lt := (h.step_le si hy).mp e
  obtain ⟨l,u⟩ := ih ((h.succ_iff ..).mpr (.inr lt))
  refine ⟨_,advance h u si (h.succ_nat hy) ?_⟩
  intro b c hb hc
  rw [row h si hb hc (((h.succ_iff ..).mp e).imp Eq.symm id),
    row h si hb hc (.inr lt),h.succ_iff y c]
  grind

theorem block : ∀ i, nat M i → ∀ x, nat M x →
    (M.mem x i → ∃ k, idx M x i k) ∧ (x = i ∨ M.mem x i → ∃ k, idx M i x k) := by
  let q : Formula := .all (.imp (.mem 0 2)
    (both (.imp (.mem 0 1) (someQ (index 3 1 2 0)))
      (.imp (either (.eq 0 1) (.mem 0 1)) (someQ (index 3 2 1 0)))))
  refine h.omega_induction _ q (fun _ => M.omega) ?_ ?_ ?_
  · intro i
    unfold q
    rw [all_ok]
    apply forall_congr'
    intro x
    rw [imp_ok,mem_ok,both_ok,imp_ok,imp_ok,either_ok,eq_ok,mem_ok,some_ok,some_ok]
    apply imp_congr_right
    intro _
    exact and_congr (imp_congr_right fun _ => exists_congr fun _ => index_ok h _ 3 1 2 0 rfl)
      (imp_congr_right fun _ => exists_congr fun _ => index_ok h _ 3 2 1 0 rfl)
  · intro x _
    refine ⟨fun e => False.elim (h.empty_spec x e),?_⟩
    rintro (rfl|e)
    · exact ⟨_,empty_start h⟩
    · exact False.elim (h.empty_spec _ e)
  intro i hi ih x hx
  obtain ⟨k,dk⟩ := (ih i hi).2 (.inl rfl)
  exact ⟨col_block h dk x hx,fun u => row_block h dk x hx ((h.succ_iff ..).mpr u)⟩

theorem index_total {i j : M.obj} (hi : nat M i) (hj : nat M j) : ∃ k, idx M i j k := by
  rcases h.omega_ord.2.2 i j hi hj with eq|lt|gt
  · exact (block h i hi j hj).2 (.inl eq.symm)
  · exact (block h j hj i hi).1 lt
  · exact (block h i hi j hj).2 (.inr gt)

theorem no_shortening {i j S : M.obj} (hi : nat M i) (hj : nat M j) (ij : M.mem i j)
    (a : M.Equinum i S) (b : M.Equinum j S) : False := by
  obtain ⟨f,mf,_,sf⟩ := a
  obtain ⟨g,mg,ig,_⟩ := b
  let q := someQ (someQ (both (ord 2 1 0) (someQ
    (both (cell 5 2 0) (cell 4 1 0)))))
  obtain ⟨G,hG⟩ := h.separation q (push f fun _ => g) (M.power (M.power M.omega))
  have eq : ∀ x y, nat M x → nat M y → (M.atPair G x y ↔
      ∃ v, M.atPair g x v ∧ M.atPair f y v) := by
    intro x y nx ny
    unfold Sets.atPair
    rw [hG]
    simp only [q,some_ok,both_ok,ord_ok _ h,cell_ok _ h,push]
    constructor
    · rintro ⟨_,u,v,e,w⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      exact w
    · exact fun u => ⟨h.ordered_in nx ny,x,y,rfl,u⟩
  have sub : M.sub (M.succ i) j := by
    intro t ht
    rcases (h.succ_iff ..).mp ht with e|e
    · exact e.symm ▸ ij
    · exact lt_trans h hj e ij
  apply pigeon h i hi G
  intro x hx
  have xj := sub _ ((h.succ_iff ..).mpr hx)
  obtain ⟨y,yi,fy⟩ := sf _ (mg.2 x xj).1
  have ny := h.lt_nat hi yi
  refine ⟨y,yi,(eq _ _ (h.lt_nat hj xj) ny).mpr ⟨_,(mg.2 x xj).2,fy ▸ (mf.2 _ yi).2⟩,?_⟩
  intro z hz zy
  have zj := sub _ ((h.succ_iff ..).mpr hz)
  obtain ⟨v,gv,fv⟩ := (eq _ _ (h.lt_nat hj zj) ny).mp zy
  exact ig z x zj xj ((h.fmap mg gv).2.trans (((h.fmap mf fv).2.symm).trans fy))

theorem index_unique {i j k l : M.obj} (u : idx M i j k) (v : idx M i j l) : k = l := by
  obtain ⟨S,hs⟩ := h.segment_exists i j
  obtain ⟨_,_,nk,ek⟩ := (idx_segment h hs).mp u
  obtain ⟨_,_,nl,el⟩ := (idx_segment h hs).mp v
  rcases h.omega_ord.2.2 _ _ nk nl with eq|lt|gt
  · exact eq
  · exact False.elim (no_shortening h nk nl lt ek el)
  · exact False.elim (no_shortening h nl nk gt el ek)
end Brief824.Address
