import CoinBank

/-! Every internal open admits an approximation by one square from
below, with arbitrarily cheap open remainder. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {I O K H n k : V}
include h

theorem coin_zero_cap (opn : M.SquareOpen I (h.space I h.tape) O) :
    M.CostCover I (h.space I h.tape) M.zero O := by
  refine ⟨opn,h.cheap_iff.mpr ?_⟩
  intro n _ K _ B ib
  let W := h.space K M.two
  let Y := h.prod (h.space M.zero M.two) B
  have tot (x) (hx : M.E x Y) : ∃ y, M.E y W ∧ x = M.op M.zero y ∧
      ∀ z, M.E z W → x = M.op M.zero z → z = y := by
    obtain ⟨p,y,hp,hy,rfl⟩ := h.prod_iff.mp hx
    have eq : p = M.zero := by
      apply h.ext
      intro z
      constructor
      · intro hz
        obtain ⟨i,_,hi,_⟩ := (h.space_iff.mp hp).1 _ hz
        exact (h.empty hi).elim
      · intro hz
        exact (h.empty hz).elim
    exact ⟨y,((ib _).mp hy).1,h.op_inj.mpr ⟨eq,rfl⟩,fun _ _ e => (h.op_inj.mp e).2.symm⟩
  obtain ⟨g,fg,eg⟩ := h.function Y W (fun x y => x = M.op M.zero y) (by zf_form) tot
  exact ⟨g,fg,fun _ _ _ a b => ((eg _ _).mp a).2.2.trans ((eg _ _).mp b).2.2.symm⟩

theorem coin_approx_open (si : M.Sub I M.N)
    (opn : M.SquareOpen I (h.space I h.tape) O) (hk : M.E k M.N) :
    ∃ n Q, M.E n M.N ∧ M.CostCover I (h.space I h.tape) k Q ∧ M.Sub Q O ∧
      ∀ x, M.E x O → ¬ M.E x Q → ∀ y, M.E y (h.space I h.tape) →
        TakeNear M I n x y → M.E y O := by
  let R := h.space I h.tape
  let P := fun k => ∃ n Q, M.E n M.N ∧ M.CostCover I R k Q ∧ M.Sub Q O ∧
    ∀ x, M.E x O → ¬ M.E x Q → ∀ y, M.E y R → TakeNear M I n x y → M.E y O
  have fo : M.FO P := by
    unfold P
    apply FO.ex
    apply FO.ex
    apply FO.and
    · zf_form
    apply FO.and
    · exact FO.subst₂ (p := M.CostCover I R) (M.cost_fo I R) (.prev (.prev .root)) .last
    · unfold Sub TakeNear
      zf_form
  refine h.nat_ind P fo ⟨_,_,h.ind.1,h.coin_zero_cap opn,fun _ e => e,fun _ e a => (a e).elim⟩ ?_ hk
  rintro j _ ⟨n,U,hn,cu,su,iu⟩
  obtain ⟨m,Q,hm,cq,sq,iq⟩ := h.coin_peel si cu
  obtain ⟨l,hl,nl,ml⟩ := h.take_max hn hm
  refine ⟨l,Q,hl,cq,fun _ e => su _ (sq _ e),?_⟩
  intro x xo nq y hy xy
  by_cases xu : M.E x U
  · exact su _ (iq _ xu nq y hy (coin_near ml xy))
  · exact iu _ xo xu y hy (coin_near nl xy)

theorem coin_cylinder_price (_si : M.Sub I M.N) (hn : M.E n M.N)
    (ck : M.Cells I n K) (sh : M.Sub H (h.space K M.two))
    (cap : M.DPrice k H (h.space K M.two)) :
    ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧ ∃ c, M.E c H ∧ M.Matches c x := by
  let R := h.space I h.tape
  obtain ⟨P,ep⟩ := h.sep R (fun x => ∃ c, M.E c H ∧ M.Matches c x)
    (by unfold Matches; zf_form)
  refine ⟨P,⟨⟨fun _ e => ((ep _).mp e).1,?_⟩,h.cheap_iff.mpr ?_⟩,ep⟩
  · intro x xp
    obtain ⟨_,c,hc,cx⟩ := (ep _).mp xp
    exact ⟨n,K,c,hn,ck,h.space_iff.mp (sh _ hc),cx,
      fun y hy cy => (ep _).mpr ⟨hy,c,hc,cy⟩⟩
  intro d hd D cd A ia
  obtain ⟨m,hm,dm,nm⟩ := h.take_max hd hn
  obtain ⟨L,cl⟩ := h.cells_exist I m
  obtain ⟨B,ib⟩ := h.inside_exists (h.space L M.two) R P
  have kl := coin_cells ck cl nm
  refine h.dyadic_pullback (h.df_cells hd cd) (h.df_cells hm cl) (coin_cells cd cl dm)
    (fun _ e => ((ia _).mp e).1) ?_ (F := B) ?_
  · intro a b ha fb ab
    exact (ib _).mpr ⟨h.space_iff.mpr fb,fun w hw bw =>
      ((ia _).mp ha).2 _ hw (fun _ _ _ av => bw _ _ _ (ab _ av))⟩
  refine h.match_price (h.df_cells hm cl) (h.df_cells hn ck) (fun i j => i = j) (by zf_form)
    (fun _ _ _ a b => a.symm.trans b) (fun _ _ _ a b => a.trans b.symm)
    (fun _ e => ((ib _).mp e).1) ?_ cap
  intro b c hb fc agree
  obtain ⟨fb,inside⟩ := (ib _).mp hb
  obtain ⟨x,hx,bx⟩ := h.extend_cell hm cl (h.space_iff.mp fb)
  obtain ⟨_,a,ha,ax⟩ := (ep _).mp (inside _ hx bx)
  have eq : c = a := by
    apply h.fun_ext fc (h.space_iff.mp (sh _ ha))
    intro i hi v iv
    obtain ⟨j,l,_,_,_,rfl⟩ := (ck _).mp hi
    obtain ⟨u,_,au,_⟩ := (h.space_iff.mp (sh _ ha)).2 _ hi
    obtain ⟨t,xt,tu⟩ := ax _ _ _ au
    obtain ⟨s,xs,sv⟩ := bx _ _ _ ((agree _ _ (kl _ hi) hi rfl v).mpr iv)
    obtain rfl := h.app_unique (h.space_iff.mp hx) xt xs
    exact h.app_unique (h.space_iff.mp (h.app_mem (h.space_iff.mp hx) xt).2) tu sv ▸ au
  exact eq.symm ▸ ha

/-- Cover the invariant part of any open that fails to have full
measure. Neither the open nor its complement must be invariant. -/
theorem coin_density (si : M.Sub I M.N) (opn : M.SquareOpen I (h.space I h.tape) O)
    (no : ¬ M.AE I (h.space I h.tape) (fun x => M.E x.val O)) :
    ∃ n K P, M.E n M.N ∧ M.Cells I n K ∧
      M.CostCover I (h.space I h.tape) (M.succ M.zero) P ∧
      ∀ x, M.E x (h.space I h.tape) →
        (∀ w, M.E w (h.space I h.tape) → M.Off I K x w → M.E w O) → M.E x P := by
  let R := h.space I h.tape
  have ex : ∃ k, M.E k M.N ∧ ¬ ∃ Q, M.CostCover I R k Q ∧
      ∀ x : M.El R, M.E x.val O ∨ M.E x.val Q := by
    apply Classical.byContradiction
    intro none
    exact no fun k hk => Classical.byContradiction fun e => none ⟨k,hk,e⟩
  obtain ⟨k,hk,bad⟩ := ex
  obtain ⟨p,hp,sum,_⟩ := h.add_total (h.ind.2 _ h.ind.1) hk
  obtain ⟨n,Q,hn,cq,_,approx⟩ := h.coin_approx_open si opn hp
  obtain ⟨K,ck⟩ := h.cells_exist I n
  obtain ⟨H,eh⟩ := h.sep (h.space K M.two)
    (fun c => ∃ y, M.E y R ∧ M.Matches c y ∧ ¬ M.E y O) (by unfold Matches; zf_form)
  have sh : M.Sub H (h.space K M.two) := fun _ e => ((eh _).mp e).1
  have big : ¬ M.DPrice k H (h.space K M.two) := by
    intro price
    obtain ⟨T,ct,et⟩ := h.coin_cylinder_price si hn ck sh price
    apply bad
    refine ⟨T,ct,?_⟩
    intro x
    by_cases xo : M.E x.val O
    · exact .inl xo
    obtain ⟨D,c,cd,fc,cx,_⟩ := h.take_window si x.property hn
    obtain rfl : K = D := h.ext fun d => (ck _).trans (cd d).symm
    exact .inr ((et _).mpr ⟨x.property,c,(eh _).mpr ⟨h.space_iff.mpr fc,
      x.val,x.property,cx,xo⟩,cx⟩)
  obtain ⟨P,cp,ep⟩ := h.coin_core_bound si hn ck hk sum sh big cq
  refine ⟨n,K,P,hn,ck,cp,?_⟩
  intro x hx all
  refine (ep _).mpr ⟨hx,?_⟩
  rintro w hw off ⟨c,hc,cw⟩
  obtain ⟨fc,y,hy,cy,yo⟩ := (eh _).mp hc
  apply Classical.byContradiction
  intro wq
  exact yo (approx _ (all _ hw off) wq _ hy (h.coin_common ck (h.space_iff.mp fc) hw hy cw cy))

end IU872.ZF.Ops.Model

