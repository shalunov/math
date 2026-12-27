import CoinPeel

/-! A single precision suffices for the decision problem on invariant
tests. This uses two internal cylinder removals and the old half-bank
estimate, with induction through the full internal omega. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {I n K k O x y c : V}
include h

theorem coin_common (ck : M.Cells I n K) (fc : M.IsFun c K M.two)
    (hx : M.E x (h.space I h.tape)) (hy : M.E y (h.space I h.tape))
    (cx : M.Matches c x) (cy : M.Matches c y) : TakeNear M I n x y := by
  intro i j hi ni nj t u xt yu v
  obtain ⟨b,_,cb,_⟩ := fc.2 _ ((ck _).mpr ⟨i,j,hi,ni,nj,rfl⟩)
  obtain ⟨t',xt',tb⟩ := cx _ _ _ cb
  obtain ⟨u',yu',ub⟩ := cy _ _ _ cb
  have fx := h.space_iff.mp hx
  have fy := h.space_iff.mp hy
  obtain rfl := h.app_unique fx xt xt'
  obtain rfl := h.app_unique fy yu yu'
  exact ⟨fun tv => h.app_unique (h.space_iff.mp (h.app_mem fx xt).2) tb tv ▸ ub,
    fun uv => h.app_unique (h.space_iff.mp (h.app_mem fy yu).2) ub uv ▸ tb⟩

/-- If every change of a square keeps x in O, the new open
also covers x. Only the square chosen in this argument is tested. -/
theorem coin_gain (si : M.Sub I M.N) (hk : M.E k M.N)
    (co : M.CostCover I (h.space I h.tape) (M.succ k) O) :
    ∃ l L P, M.E l M.N ∧ M.Cells I l L ∧
      M.CostCover I (h.space I h.tape) (M.succ (M.succ k)) P ∧
      ∀ x, M.E x (h.space I h.tape) →
        (∀ w, M.E w (h.space I h.tape) → M.Off I L x w → M.E w O) → M.E x P := by
  let R := h.space I h.tape
  obtain ⟨n,P,hn,cp,po,rp⟩ := h.coin_peel si co
  obtain ⟨m,Q,hm,cq,_,rq⟩ := h.coin_peel si cp
  obtain ⟨l,hl,nl,ml⟩ := h.take_max hn hm
  obtain ⟨L,cl⟩ := h.cells_exist I l
  obtain ⟨A,ia⟩ := h.inside_exists (h.space L M.two) R O
  obtain ⟨B,diff⟩ := h.sep (h.space L M.two) (fun c => ¬ M.E c A) (by zf_form)
  have sb : M.Sub B (h.space L M.two) := fun _ e => ((diff _).mp e).1
  have sm : M.Sub (M.succ M.zero) (M.succ k) := by
    intro i hi
    obtain rfl := (h.succ.mp hi).resolve_left h.empty
    exact h.ord_zero hk
  have one := h.cap_weaken (h.ind.2 _ h.ind.1) (h.ind.2 _ hk) sm co
  have cap := h.dprice_iff.mpr (h.cheap_iff.mp one.2 _ hl _ cl _ ia)
  obtain ⟨g,ig⟩ := h.coin_remaining (h.df_space (h.df_cells hl cl))
    (fun _ e => ((ia _).mp e).1) diff cap
  obtain ⟨T,ct,et⟩ := h.cost_open_tail si hl cl sb ig cq
  refine ⟨l,L,T,hl,cl,ct,?_⟩
  intro x hx all
  refine (et _).mpr ⟨hx,?_⟩
  rintro w hw ow ⟨b,bb,bw⟩
  have wo := all _ hw ow
  have miss := ((diff _).mp bb).2
  have wp : M.E w P := by
    apply Classical.byContradiction
    intro no
    apply miss
    exact (ia _).mpr ⟨sb _ bb,fun y hy by' => rp _ wo no _ hy
      (coin_near nl (h.coin_common cl (h.space_iff.mp (sb _ bb)) hw hy bw by'))⟩
  apply Classical.byContradiction
  intro no
  apply miss
  exact (ia _).mpr ⟨sb _ bb,fun y hy by' => po _ (rq _ wp no _ hy
    (coin_near ml (h.coin_common cl (h.space_iff.mp (sb _ bb)) hw hy bw by')))⟩

end IU872.ZF.Ops.Model

namespace IU872.ZF.Ops.Model.ArrayData
universe u
variable {V : Type u} {M : Ops V} {h : M.Model} {D q I a L X O : V}
variable (A : h.ArrayData D q I a)
set_option maxHeartbeats 3000000

/-- For the actual draw, covering the exceptions at precision one
already witnesses full measure. -/
theorem coin_full (d : h.Degrees D q L)
    (co : M.CostCover I (h.space I h.tape) (M.succ M.zero) O)
    (ok : ∀ x, M.E x (h.space I h.tape) → (∃ y, M.App A.draw x y ∧ M.E y X) ∨ M.E x O) :
    M.Full I (h.space I h.tape) A.draw X := by
  let R := h.space I h.tape
  let P := fun k => ∃ U, M.CostCover I R (M.succ k) U ∧
    ∀ x, M.E x R → (∃ y, M.App A.draw x y ∧ M.E y X) ∨ M.E x U
  have fo : M.FO P := by
    unfold P
    apply FO.ex
    apply FO.and
    · exact FO.subst₂ (p := M.CostCover I R) (M.cost_fo I R) (.succ (.prev .root)) .last
    · zf_form
  have step (k) (hk : M.E k M.N) (ih : P k) : P (M.succ k) := by
    obtain ⟨U,cu,hit⟩ := ih
    obtain ⟨l,L',T,hl,cl,ct,et⟩ := h.coin_gain A.subset hk cu
    refine ⟨T,ct,?_⟩
    intro x hx
    obtain ⟨y,_,xy,_⟩ := A.draws.2 _ hx
    by_cases yx : M.E y X
    · exact .inl ⟨y,xy,yx⟩
    right
    apply et _ hx
    intro w hw off
    refine (hit _ hw).resolve_left ?_
    rintro ⟨v,wv,vx⟩
    have eq := A.draw_tail d hl xy wv (by
      intro i hi t u xt wu j hj nj
      refine off _ _ hi hj ?_ _ _ xt wu
      intro e
      obtain ⟨a',b',_,_,lb,ab⟩ := (cl _).mp e
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp ab
      exact nj lb)
    exact yx (eq.symm ▸ vx)
  intro k hk
  obtain ⟨U,cu,hit⟩ := h.nat_ind P fo ⟨O,co,ok⟩ step hk
  exact ⟨U,h.cap_weaken hk (h.ind.2 _ hk) (fun _ e => h.succ.mpr (.inl e)) cu,hit⟩

end IU872.ZF.Ops.Model.ArrayData

