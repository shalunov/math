import CoinGain

/-! Price of testing an arbitrary non-small internal bank of alternative
prefixes. Split off the bank's window, apply the finite Markov estimate
to its complement coordinates, then transport the remaining price. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {I n K x c L T Q P H m p k B : V}
include h

private theorem coin_patch (si : M.Sub I M.N) (hn : M.E n M.N) (ck : M.Cells I n K)
    (hx : M.E x (h.space I h.tape)) (fc : M.IsFun c K M.two) :
    ∃ y, M.E y (h.space I h.tape) ∧ M.Matches c y ∧ M.Off I K y x := by
  obtain ⟨t,ht,tx⟩ := h.write_array (h.space_iff.mp hx)
  let rel := fun r d => ∃ i j, d = M.op i j ∧ M.Enc h.pairTable i j r
  obtain ⟨g,sg,eg⟩ := h.graph M.N K rel (by unfold rel Enc; zf_form)
  have single (r u v) (a : M.App g r u) (b : M.App g r v) : u = v := by
    obtain ⟨i,j,rfl,e⟩ := ((eg _ _).mp a).2.2
    obtain ⟨l,m,rfl,d⟩ := ((eg _ _).mp b).2.2
    exact h.op_inj.mpr (h.enc_inj e d)
  obtain ⟨s,fs,cs⟩ := h.read_across single sg (h.space_iff.mp ht) fc
  obtain ⟨y,fy,sy⟩ := h.read_array si (h.space_iff.mpr fs)
  refine ⟨y,h.space_iff.mpr fy,?_,?_⟩
  · intro i j v cv
    have e := (h.app_mem fc cv).1
    obtain ⟨i',j',hi,_,nj,d⟩ := (ck _).mp e
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp d
    obtain ⟨u,_,yu,_⟩ := fy.2 _ hi
    obtain ⟨r,hr,enc,_⟩ := h.pair_table_total (si _ hi) ((h.nat_props hn).1 _ nj)
    have gr := (eg _ _).mpr ⟨hr,e,i,j,rfl,enc⟩
    exact ⟨u,yu,(sy _ hi _ yu _ _ enc v).mpr ((cs.1 _ _ gr _).mpr cv)⟩
  · intro i j hi hj nk u v yu xv b
    obtain ⟨r,_,enc,_⟩ := h.pair_table_total (si _ hi) hj
    have no : ¬ ∃ d, M.App g r d := by
      rintro ⟨d,gd⟩
      obtain ⟨_,dk,l,m,rfl,a⟩ := (eg _ _).mp gd
      exact nk (h.op_inj.mpr (h.enc_inj a enc) ▸ dk)
    exact (sy _ hi _ yu _ _ enc b).trans ((cs.2 _ no b).trans (tx _ hi _ xv _ _ enc b).symm)


private theorem coin_markov (si : M.Sub I M.N) (hn : M.E n M.N) (ck : M.Cells I n K)
    (hm : M.E m M.N) (cl : M.Cells I m L) (kl : M.Sub K L)
    (hk : M.E k M.N) (sum : M.AddTrace (M.succ M.zero) k p)
    (sh : M.Sub H (h.space K M.two)) (big : ¬ M.DPrice k H (h.space K M.two))
    (cq : M.CostCover I (h.space I h.tape) p Q)
    (tail : ∀ y, M.E y P → ∀ x, M.E x (h.space I h.tape) → M.Off I K y x →
      (∃ c, M.E c H ∧ M.Matches c x) → M.E x Q)
    (ib : M.Inside (h.space L M.two) (h.space I h.tape) P B) :
    M.DPrice (M.succ M.zero) B (h.space L M.two) := by
  obtain ⟨T,tk⟩ := h.sep L (fun d => ¬ M.E d K) (by zf_form)
  have tl : M.Sub T L := fun _ e => ((tk _).mp e).1
  have diff : M.Diff L T K := fun d => ⟨fun e => ⟨kl _ e,fun t => ((tk _).mp t).2 e⟩,
    fun e => Classical.byContradiction fun a => e.2 ((tk _).mpr ⟨e.1,a⟩)⟩
  let X := h.space T M.two
  let Y := h.space K M.two
  obtain ⟨A,ea⟩ := h.sep X (fun t => ∃ b, M.E b B ∧ M.Sub t b) (by unfold Sub; zf_form)
  have sa : M.Sub A X := fun _ e => ((ea _).mp e).1
  have dl := h.df_cells hm cl
  have dt := h.df_sub dl tl
  have dk := h.df_cells hn ck
  obtain ⟨F,cf⟩ := h.inside_exists (h.space L M.two) (h.space I h.tape) Q
  have cap := h.dprice_iff.mpr (h.cheap_iff.mp cq.2 _ hm _ cl _ cf)
  have typed : M.Sub (h.prod A H) (h.prod X Y) := by
    intro z hz
    obtain ⟨t,c,ht,hc,rfl⟩ := h.prod_iff.mp hz
    exact h.op_mem.mpr ⟨sa _ ht,sh _ hc⟩
  have price : M.DPrice p (h.prod A H) (h.prod X Y) := by
    refine h.split_price tl diff typed ?_ cap
    intro t c u tc fu tu cu
    obtain ⟨ta,ch⟩ := h.op_mem.mp tc
    obtain ⟨ht,b,hb,tb⟩ := (ea _).mp ta
    obtain ⟨fb,into⟩ := (ib _).mp hb
    obtain ⟨a,fa,ab⟩ := h.dyadic_restrict kl (h.space_iff.mp fb)
    refine (cf _).mpr ⟨h.space_iff.mpr fu,?_⟩
    intro x hx ux
    obtain ⟨y,hy,ay,off⟩ := h.coin_patch si hn ck hx fa
    refine tail _ (into _ hy ?_) _ hx off ⟨c,ch,fun _ _ _ e => ux _ _ _ (cu _ e)⟩
    intro i j v bv
    have ij := (h.app_mem (h.space_iff.mp fb) bv).1
    by_cases e : M.E (M.op i j) K
    · obtain ⟨d,_,av,_⟩ := fa.2 _ e
      obtain rfl := h.app_unique (h.space_iff.mp fb) bv (ab _ av : M.App b (M.op i j) d)
      exact ay _ _ _ av
    · obtain ⟨i',j',hi,_,mj,r⟩ := (cl _).mp ij
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp r
      obtain ⟨d,_,tv,_⟩ := (h.space_iff.mp ht).2 _ ((tk _).mpr ⟨ij,e⟩)
      obtain rfl := h.app_unique (h.space_iff.mp fb) bv (tb _ tv : M.App b (M.op i j) d)
      obtain ⟨w,xw,wv⟩ := ux _ _ _ (tu _ tv)
      obtain ⟨s,_,ys,_⟩ := (h.space_iff.mp hy).2 _ hi
      exact ⟨s,ys,(off _ _ hi ((h.nat_props hm).1 _ mj) e _ _ ys xw v).mpr wv⟩
  obtain ⟨y,fy,_⟩ := h.const_fun K h.zero_bit
  have small : M.DPrice (M.succ M.zero) A X := by
    refine h.match_markov (h.df_space dt) (h.df_space dk)
      (h.ind.2 _ h.ind.1) hk sum sa typed price ?_ ⟨y,h.space_iff.mpr fy⟩
    intro t ht C ec
    have eq : C = H := by
      apply h.ext
      intro c
      exact (ec _).trans ⟨fun a => (h.op_mem.mp a.2).2,
        fun a => ⟨sh _ a,h.op_mem.mpr ⟨ht,a⟩⟩⟩
    exact eq.symm ▸ big
  refine h.match_price dl dt (fun i j => i = j) (by zf_form)
    (fun _ _ _ e a => e.symm.trans a) (fun _ _ _ e a => e.trans a.symm)
    (fun _ e => ((ib _).mp e).1) ?_ small
  intro b t bb ft agree
  refine (ea _).mpr ⟨h.space_iff.mpr ft,b,bb,?_⟩
  intro z hz
  obtain ⟨i,v,hi,_,rfl⟩ := ft.1 _ hz
  exact (agree _ _ (tl _ hi) hi rfl v).mpr hz

theorem coin_core_bound (si : M.Sub I M.N) (hn : M.E n M.N) (ck : M.Cells I n K)
    (hk : M.E k M.N) (sum : M.AddTrace (M.succ M.zero) k p)
    (sh : M.Sub H (h.space K M.two)) (big : ¬ M.DPrice k H (h.space K M.two))
    (cq : M.CostCover I (h.space I h.tape) p Q) :
    ∃ P, M.CostCover I (h.space I h.tape) (M.succ M.zero) P ∧ ∀ x,
      M.E x P ↔ M.E x (h.space I h.tape) ∧ ∀ w, M.E w (h.space I h.tape) →
        M.Off I K x w → (∃ c, M.E c H ∧ M.Matches c w) → M.E w Q := by
  obtain ⟨P,opn,ep⟩ := h.open_tail si hn ck sh cq.1
  refine ⟨P,⟨opn,h.cheap_iff.mpr ?_⟩,ep⟩
  intro a ha D cd A ca
  obtain ⟨m,hm,nm,am⟩ := h.take_max hn ha
  obtain ⟨L,cl⟩ := h.cells_exist I m
  obtain ⟨B,ib⟩ := h.inside_exists (h.space L M.two) (h.space I h.tape) P
  have cap := h.coin_markov si hn ck hm cl (coin_cells ck cl nm) hk sum sh big cq
    (fun _ e => ((ep _).mp e).2) ib
  refine h.dyadic_pullback (h.df_cells ha cd) (h.df_cells hm cl) (coin_cells cd cl am)
    (fun _ e => ((ca _).mp e).1) ?_ cap
  intro b u bb fu bu
  exact (ib _).mpr ⟨h.space_iff.mpr fu,fun w hw uw =>
    ((ca _).mp bb).2 w hw (fun _ _ _ e => uw _ _ _ (bu _ e))⟩

end IU872.ZF.Ops.Model

