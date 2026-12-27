import CoinRemain

/-! Remove a finite union of cylinders from an open cover. One can gain
one bit of precision while losing only cylinders entirely in the cover. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {I n m K L O A k x y c : V}

theorem coin_cells (ck : M.Cells I n K) (cl : M.Cells I m L)
    (nm : M.Sub n m) : M.Sub K L := by
  intro d hd
  obtain ⟨i,j,hi,ni,nj,rfl⟩ := (ck _).mp hd
  exact (cl _).mpr ⟨i,j,hi,nm _ ni,nm _ nj,rfl⟩

theorem coin_near (nm : M.Sub n m) (xy : TakeNear M I m x y) : TakeNear M I n x y :=
  fun i j hi ni nj => xy i j hi (nm _ ni) (nm _ nj)

include h
theorem coin_match (ck : M.Cells I n K) (fc : M.IsFun c K M.two)
    (hy : M.E y (h.space I h.tape)) (cx : M.Matches c x)
    (near : TakeNear M I n y x) : M.Matches c y := by
  intro i j b a
  obtain ⟨i',j',hi,ni,nj,e⟩ := (ck _).mp (h.app_mem fc a).1
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
  obtain ⟨t,xt,tb⟩ := cx _ _ _ a
  obtain ⟨u,_,yu,_⟩ := (h.space_iff.mp hy).2 _ hi
  exact ⟨u,yu,(near i j hi ni nj u t yu xt b).mpr tb⟩

private theorem coin_trim (si : M.Sub I M.N) (hn : M.E n M.N)
    (ck : M.Cells I n K) (sa : M.Sub A (h.space K M.two))
    (oo : M.SquareOpen I (h.space I h.tape) O) :
    ∃ P, M.SquareOpen I (h.space I h.tape) P ∧ ∀ x,
      M.E x P ↔ M.E x O ∧ ∀ a, M.E a A → ¬ M.Matches a x := by
  obtain ⟨P,ep⟩ := h.sep O (fun x => ∀ a, M.E a A → ¬ M.Matches a x)
    (by unfold Matches; zf_form)
  refine ⟨P,⟨fun _ e => oo.1 _ ((ep _).mp e).1,?_⟩,ep⟩
  intro x xp
  obtain ⟨xo,no⟩ := (ep _).mp xp
  obtain ⟨m,hm,into⟩ := h.take_neighborhood oo xo
  obtain ⟨l,hl,nl,ml⟩ := h.take_max hn hm
  obtain ⟨D,f,cd,ff,fx,near⟩ := h.take_window si (oo.1 _ xo) hl
  refine ⟨l,D,f,hl,cd,ff,fx,?_⟩
  intro y hy fy
  have xy := near _ hy fy
  refine (ep _).mpr ⟨into _ hy (coin_near ml xy),?_⟩
  intro a aa ay
  exact no _ aa (h.coin_match ck (h.space_iff.mp (sa _ aa)) (oo.1 _ xo) ay (coin_near nl xy))

/-- The remainder meets the halved budget at every resolution,
including resolutions earlier than the removed cylinders. -/
theorem coin_peel (si : M.Sub I M.N) (co : M.CostCover I (h.space I h.tape) k O) :
    ∃ n P, M.E n M.N ∧ M.CostCover I (h.space I h.tape) (M.succ k) P ∧
      M.Sub P O ∧ ∀ x, M.E x O → ¬ M.E x P →
        ∀ y, M.E y (h.space I h.tape) → TakeNear M I n x y → M.E y O := by
  let R := h.space I h.tape
  by_cases small : M.Cheap I R (M.succ k) O
  · exact ⟨_,O,h.ind.1,⟨co.1,small⟩,fun _ e => e,fun _ e no => (no e).elim⟩
  have ex : ∃ n K A, M.E n M.N ∧ M.Cells I n K ∧ M.Inside (h.space K M.two) R O A ∧
      ¬ M.DPrice (M.succ k) A (h.space K M.two) := by
    apply Classical.byContradiction
    intro no
    apply small
    apply h.cheap_iff.mpr
    intro n hn K ck A ia
    exact h.dprice_iff.mp (Classical.byContradiction fun bad => no ⟨n,K,A,hn,ck,ia,bad⟩)
  obtain ⟨n,K,A,hn,ck,ia,big⟩ := ex
  have sa : M.Sub A (h.space K M.two) := fun _ e => ((ia _).mp e).1
  obtain ⟨P,opn,ep⟩ := h.coin_trim si hn ck sa co.1
  refine ⟨n,P,hn,⟨opn,h.cheap_iff.mpr ?_⟩,fun _ e => ((ep _).mp e).1,?_⟩
  · intro d hd D cd B ib
    obtain ⟨m,hm,nm,dm⟩ := h.take_max hn hd
    obtain ⟨L,cl⟩ := h.cells_exist I m
    have kl := coin_cells ck cl nm
    have dl := coin_cells cd cl dm
    let H := h.space L M.two
    obtain ⟨F,cf⟩ := h.inside_exists H R O
    obtain ⟨G,cg⟩ := h.inside_exists H R P
    obtain ⟨U,cu⟩ := h.sep H (fun b => ∃ a, M.E a A ∧ M.Sub a b) (by unfold Sub; zf_form)
    have cap := h.dprice_iff.mpr (h.cheap_iff.mp co.2 _ hm _ cl _ cf)
    have price : M.DPrice (M.succ k) G H := by
      refine h.coin_price_rest (A := U) (h.df_space (h.df_cells hm cl)) ?_ ?_ ?_ cap ?_
      · intro b e
        obtain ⟨hb,a,aa,ab⟩ := (cu _).mp e
        exact (cf _).mpr ⟨hb,fun w hw bw =>
          ((ia _).mp aa).2 _ hw (fun _ _ _ v => bw _ _ _ (ab _ v))⟩
      · intro b e
        obtain ⟨hb,all⟩ := (cg _).mp e
        exact (cf _).mpr ⟨hb,fun w hw bw => ((ep _).mp (all w hw bw)).1⟩
      · intro b e t
        obtain ⟨hb,a,aa,ab⟩ := (cu _).mp e
        obtain ⟨w,hw,bw⟩ := h.extend_cell hm cl (h.space_iff.mp hb)
        have wp := ((cg _).mp t).2 _ hw bw
        exact ((ep _).mp wp).2 a aa (fun _ _ _ v => bw _ _ _ (ab _ v))
      · intro pr
        apply big
        exact h.dprice_iff.mpr (h.dyadic_pullback (h.df_cells hn ck) (h.df_cells hm cl)
          kl sa (fun a b aa fb ab => (cu _).mpr ⟨h.space_iff.mpr fb,a,aa,ab⟩) pr)
    refine h.dyadic_pullback (h.df_cells hd cd) (h.df_cells hm cl) dl
      (fun _ e => ((ib _).mp e).1) ?_ price
    intro a b aa fb ab
    exact (cg _).mpr ⟨h.space_iff.mpr fb,fun w hw bw =>
      ((ib _).mp aa).2 w hw (fun _ _ _ v => bw _ _ _ (ab _ v))⟩
  · intro x xo np y hy xy
    apply Classical.byContradiction
    intro no
    apply np
    refine (ep _).mpr ⟨xo,?_⟩
    intro a aa ax
    have yx : TakeNear M I n y x :=
      fun i j hi ni nj u v yu xv b => (xy i j hi ni nj v u xv yu b).symm
    exact no (((ia _).mp aa).2 _ hy (h.coin_match ck (h.space_iff.mp (sa _ aa)) hy ax yx))

end IU872.ZF.Ops.Model

