import CoinPositive
import CoinDensity

/-! Equivalence between fullness and containment of one positive
closed subset of the tape codes of an event. An undecided event
induces an internal two-coloring splitting every positive closed set. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {I O : V}

theorem coin_core_positive (si : M.Sub I M.N) (pos : h.CoinPositive O) :
    ∃ P, M.SquareOpen I (h.space I h.tape) P ∧
      (∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧
        ∀ t, M.E t h.tape → h.Read I t x → M.E t O) ∧
      ¬ M.AE I (h.space I h.tape) (fun x => M.E x.val P) := by
  obtain ⟨sub,opn,k,hk,big⟩ := pos
  obtain ⟨P,cp,ep⟩ := h.coin_core si sub opn
  refine ⟨P,cp,ep,?_⟩
  intro full
  obtain ⟨U,cu,hit⟩ := full _ hk
  obtain ⟨V',cv,ev⟩ := h.coin_lift si cu
  obtain ⟨t,ht,no,nv⟩ := big _ cv
  obtain ⟨x,fx,tx⟩ := h.read_array si ht
  have xu := (hit ⟨x,h.space_iff.mpr fx⟩).resolve_left
    (fun xp => no (((ep _).mp xp).2 _ ht tx))
  exact nv ((ev _).mpr ⟨ht,x,xu,tx⟩)

theorem coin_lift_positive (si : M.Sub I M.N)
    (co : M.CostCover I (h.space I h.tape) M.two O) :
    ∃ P, h.CoinPositive P ∧
      ∀ t, M.E t P ↔ M.E t h.tape ∧ ∃ x, M.E x O ∧ h.Read I t x := by
  obtain ⟨P,cp,ep⟩ := h.coin_lift si co
  have one := h.ind.2 _ h.ind.1
  refine ⟨P,⟨cp.1,cp.2.1,M.two,h.ind.2 _ one,?_⟩,ep⟩
  intro Q cq
  obtain ⟨U,cu,eu⟩ := h.coin_project si cq
  obtain ⟨W,cw,ew⟩ := h.costCover_union si one co cu
  apply Classical.byContradiction
  intro none
  refine h.full_too_large I _ W ?_ cw.2
  intro x hx
  apply (ew _).mpr
  by_cases xo : M.E x O
  · exact .inl xo
  right
  refine (eu _).mpr ⟨hx,?_⟩
  intro t ht tx
  apply Classical.byContradiction
  intro nq
  refine none ⟨t,ht,?_,nq⟩
  intro tp
  obtain ⟨_,y,yo,ty⟩ := (ep _).mp tp
  exact xo (h.read_unique si (h.space_iff.mp (co.1.1 _ yo)) (h.space_iff.mp hx) ty tx ▸ yo)

namespace ArrayData
variable {h} {D q a L X Y : V} (A : h.ArrayData D q I a)

def CoinDraw (t x : V) :=
  ∃ w, M.E w (h.space I h.tape) ∧ h.Read I t w ∧ M.App A.draw w x

theorem coin_draw (t : V) (ht : M.E t h.tape) :
    ∃ x, M.E x (h.space I D) ∧ A.CoinDraw t x ∧ ∀ y, A.CoinDraw t y → y = x := by
  obtain ⟨w,fw,tw⟩ := h.read_array A.subset ht
  obtain ⟨x,hx,wx,u⟩ := A.draws.2 _ (h.space_iff.mpr fw)
  refine ⟨x,hx,⟨w,h.space_iff.mpr fw,tw,wx⟩,?_⟩
  rintro y ⟨v,hv,tv,vy⟩
  exact u _ (h.read_unique A.subset (h.space_iff.mp hv) fw tv tw ▸ vy)

theorem coin_mass_iff (d : h.Degrees D q L) (sub : M.Sub X (h.space I D)) :
    M.E X A.law ↔ ∃ O, h.CoinPositive O ∧
      ∀ t x, M.E t h.tape → ¬ M.E t O → A.CoinDraw t x → M.E x X := by
  constructor
  · intro large
    obtain ⟨U,cu,hit⟩ := ((A.full _).mp large).2 M.two (h.ind.2 _ (h.ind.2 _ h.ind.1))
    obtain ⟨P,pos,ep⟩ := h.coin_lift_positive A.subset cu
    refine ⟨P,pos,?_⟩
    rintro t x ht np ⟨w,hw,tw,wx⟩
    obtain ⟨y,wy,yx⟩ := (hit w hw).resolve_right (fun wu => np ((ep _).mpr ⟨ht,w,wu,tw⟩))
    exact h.app_unique A.draws wy wx ▸ yx
  · rintro ⟨O,pos,good⟩
    obtain ⟨U,opn,eu,no⟩ := h.coin_core_positive A.subset pos
    obtain ⟨n,K,P,hn,ck,cp,ep⟩ := h.coin_density A.subset opn no
    refine (A.full _).mpr ⟨sub,A.coin_full d cp ?_⟩
    intro x hx
    obtain ⟨y,_,xy,_⟩ := A.draws.2 _ hx
    by_cases e : M.E y X
    · exact .inl ⟨y,xy,e⟩
    right
    apply ep _ hx
    intro w hw off
    obtain ⟨v,_,wv,_⟩ := A.draws.2 _ hw
    have eq := A.draw_tail d hn xy wv (by
      intro i hi t u xt wu j hj nj
      refine off _ _ hi hj ?_ _ _ xt wu
      intro ij
      obtain ⟨i',j',_,_,nj',ee⟩ := (ck _).mp ij
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp ee
      exact nj nj')
    subst v
    refine (eu _).mpr ⟨hw,?_⟩
    intro t ht tw
    exact Classical.byContradiction fun to' => e (good _ _ ht to' ⟨w,hw,tw,wv⟩)

private theorem coin_limit {n : V} (hn : M.E n M.N) :
    ∃ m, M.E m M.N ∧ ∀ i j k, M.E k n → M.Enc h.pairTable i j k → M.E j m := by
  let p := fun n => ∃ m, M.E m M.N ∧ ∀ i j k, M.E k n → M.Enc h.pairTable i j k → M.E j m
  refine h.nat_ind p (by unfold p Enc; zf_form)
    ⟨_,h.ind.1,fun _ _ _ a => (h.empty a).elim⟩ ?_ hn
  rintro n hn ⟨m,hm,ih⟩
  obtain ⟨a,b,e,uniq⟩ := h.unpair_total hn
  obtain ⟨l,hl,ml,bl⟩ := h.take_max hm (h.ind.2 _ ((h.pairTable_spec _ _ _).mp e).2.1)
  refine ⟨l,hl,?_⟩
  intro i j k hk enc
  rcases h.succ.mp hk with old|rfl
  · exact ml _ (ih _ _ _ old enc)
  · exact bl _ (h.succ.mpr (.inr (uniq _ _ enc).2))

theorem coin_tail (d : h.Degrees D q L) {n s t x y : V} (hn : M.E n M.N)
    (sx : A.CoinDraw s x) (ty : A.CoinDraw t y)
    (tail : ∀ k, M.E k M.N → ¬ M.E k n → ∀ v, M.App s k v ↔ M.App t k v) : x = y := by
  obtain ⟨w,_,sw,wx⟩ := sx
  obtain ⟨z,_,tz,zy⟩ := ty
  obtain ⟨m,hm,bound⟩ := coin_limit (h := h) hn
  apply A.draw_tail d hm wx zy
  intro i hi a b wa zb j hj nj v
  obtain ⟨k,hk,e,_⟩ := h.pair_table_total (A.subset _ hi) hj
  exact (sw _ hi _ wa _ _ e v).trans ((tail _ hk (fun a => nj (bound _ _ _ a e)) v).trans
    (tz _ hi _ zb _ _ e v).symm)
end ArrayData

def CoinSplit :=
  ∃ T, M.Sub T h.tape ∧
    (∀ n s t, M.E n M.N → M.E s h.tape → M.E t h.tape →
      (∀ k, M.E k M.N → ¬ M.E k n → ∀ v, M.App s k v ↔ M.App t k v) →
      (M.E s T ↔ M.E t T)) ∧
    ∀ O, h.CoinPositive O →
      (∃ t, M.E t h.tape ∧ ¬ M.E t O ∧ M.E t T) ∧
      (∃ t, M.E t h.tape ∧ ¬ M.E t O ∧ ¬ M.E t T)

namespace ArrayData
variable {h} {D q a L : V} (A : h.ArrayData D q I a)

theorem coin_split (d : h.Degrees D q L) (bad : A.ApproxFailure) : h.CoinSplit := by
  apply Classical.byContradiction
  intro no
  obtain ⟨B,k,sb,hk,fail⟩ := bad
  apply fail
  refine (A.zeroOne_iff_window d).mp ?_ B sb k hk
  intro X sub
  obtain ⟨Y,ey⟩ := h.sep (h.space I D) (fun x => ¬ M.E x X) (by zf_form)
  by_cases xok : M.E X A.law
  · exact .inl xok
  by_cases yok : M.E Y A.law
  · exact .inr ⟨Y,yok,ey⟩
  exfalso
  apply no
  obtain ⟨T,et⟩ := h.sep h.tape (fun t => ∃ x, A.CoinDraw t x ∧ M.E x X)
    (by unfold CoinDraw Read Enc; zf_form)
  have test (s x) (hs : M.E s h.tape) (sx : A.CoinDraw s x) :
      M.E s T ↔ M.E x X := by
    obtain ⟨a,_,_,u⟩ := A.coin_draw _ hs
    obtain rfl := u _ sx
    refine ⟨?_,fun e => (et _).mpr ⟨hs,x,sx,e⟩⟩
    intro st
    obtain ⟨_,y,sy,yx⟩ := (et _).mp st
    exact u _ sy ▸ yx
  refine ⟨T,fun _ e => ((et _).mp e).1,?_,?_⟩
  · intro n s t hn hs ht same
    obtain ⟨x,_,sx,_⟩ := A.coin_draw _ hs
    obtain ⟨y,_,ty,_⟩ := A.coin_draw _ ht
    obtain rfl := A.coin_tail d hn sx ty same
    exact (test s x hs sx).trans (test t x ht ty).symm
  · intro O pos
    constructor
    · apply Classical.byContradiction
      intro miss
      have sy : M.Sub Y (h.space I D) := fun _ e => ((ey _).mp e).1
      apply yok
      refine (A.coin_mass_iff d sy).mpr ⟨O,pos,?_⟩
      intro s x hs ns sx
      have ⟨w,_,_,wx⟩ := sx
      exact (ey _).mpr ⟨(h.app_mem A.draws wx).2,fun e =>
        miss ⟨s,hs,ns,(et _).mpr ⟨hs,x,sx,e⟩⟩⟩
    · apply Classical.byContradiction
      intro miss
      apply xok
      refine (A.coin_mass_iff d sub).mpr ⟨O,pos,?_⟩
      intro s x hs ns sx
      exact Classical.byContradiction fun e => miss ⟨s,hs,ns,fun a => e ((test _ _ hs sx).mp a)⟩

end ArrayData

end IU872.ZF.Ops.Model

