import MatchResidual

/-!
Project a prefix-open cover of binary tapes onto the arrays whose entire
coding fiber it covers. The projection uses the frozen arithmetic pairing.
Compactness handles the unused positions and a finite partial matching
transports the price without changing the exponent.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I k O x : V}
set_option maxHeartbeats 2500000

/-- Prefix openness and the original dyadic price test on every
initial segment of the internal natural numbers. -/
def PrefixCap (k Y O : V) : Prop :=
  M.Sub O Y ∧
  (∀ t, M.E t O → ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧ M.Sub c t ∧
    ∀ u, M.E u Y → M.Sub c u → M.E u O) ∧
  ∀ n, M.E n M.N → ∀ B,
    (∀ c, M.E c B ↔ M.IsFun c n M.two ∧ ∀ t, M.E t Y → M.Sub c t → M.E t O) →
    M.DPrice k B (h.space n M.two)

/-- If all codes of x are covered, one square of x suffices to force
coverage of every code. Otherwise the internal branch construction
produces an uncovered limit tape coding x itself. -/
private theorem coin_near (si : M.Sub I M.N) (cap : h.PrefixCap k h.tape O)
    (whole : ∀ t, M.E t h.tape → h.Read I t x → M.E t O) :
    ∃ n, M.E n M.N ∧ ∀ u, M.E u (h.space I h.tape) → TakeNear M I n x u →
      ∀ t, M.E t h.tape → h.Read I t u → M.E t O := by
  apply Classical.byContradiction
  intro fail
  let Q := fun n t => ¬ M.E t O ∧ ∃ u, M.E u (h.space I h.tape) ∧
    TakeNear M I n x u ∧ h.Read I t u
  obtain ⟨F,_,ef⟩ := h.graph M.N h.tape Q
    (by unfold Q TakeNear Read Enc; zf_form)
  have often (n) (hn : M.E n M.N) : ∃ t, M.App F n t := by
    apply Classical.byContradiction
    intro none
    refine fail ⟨n,hn,?_⟩
    intro u hu close t ht tu
    exact Classical.byContradiction (fun outside =>
      none ⟨t,(ef _ _).mpr ⟨hn,ht,outside,u,hu,close,tu⟩⟩)
  obtain ⟨y,hy,late⟩ := h.dyadic_compact_tape F
    (fun _ _ e => ((ef _ _).mp e).2.1) often
  have yx : h.Read I y x := by
    intro i hi r xr j l enc v
    obtain ⟨_,hj,hl,_⟩ := (h.pairTable_spec _ _ _).mp enc
    obtain ⟨b,hb,ib,jb⟩ := h.take_max (h.ind.2 _ (si i hi)) (h.ind.2 _ hj)
    obtain ⟨m,t,_,bm,mt,same⟩ := late _ (h.ind.2 _ hl) b hb
    obtain ⟨_,_,_,u,hu,near,tu⟩ := (ef _ _).mp mt
    obtain ⟨s,_,us,_⟩ := (h.space_iff.mp hu).2 _ hi
    have rs := near i j hi (bm _ (ib _ h.ord_next)) (bm _ (jb _ h.ord_next)) r s xr us v
    exact rs.trans ((tu _ hi _ us _ _ enc v).trans (same _ h.ord_next v).symm)
  obtain ⟨n,c,hn,fc,cy,inside⟩ := cap.2.1 y (whole y hy yx)
  obtain ⟨_,t,_,_,mt,same⟩ := late n hn _ h.ind.1
  obtain ⟨_,ht,outside,_⟩ := (ef _ _).mp mt
  apply outside
  apply inside t ht
  intro a ha
  obtain ⟨j,v,hj,_,rfl⟩ := fc.1 _ ha
  exact (same j hj v).mp (cy _ ha)

private theorem coin_core (si : M.Sub I M.N) (cap : h.PrefixCap k h.tape O) :
    ∃ P, M.SquareOpen I (h.space I h.tape) P ∧
      ∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧
        ∀ t, M.E t h.tape → h.Read I t x → M.E t O := by
  obtain ⟨P,ep⟩ := h.sep (h.space I h.tape)
    (fun x => ∀ t, M.E t h.tape → h.Read I t x → M.E t O)
    (by unfold Read Enc; zf_form)
  refine ⟨P,⟨fun _ e => ((ep _).mp e).1,?_⟩,ep⟩
  intro x xp
  obtain ⟨hx,whole⟩ := (ep _).mp xp
  obtain ⟨n,hn,inside⟩ := h.coin_near si cap whole
  obtain ⟨K,f,ck,ff,fx,near⟩ := h.take_window si hx hn
  exact ⟨n,K,f,hn,ck,ff,fx,fun u hu fu =>
    (ep _).mpr ⟨hu,inside _ hu (near _ hu fu)⟩⟩

/-- Array cells matched with their single tape positions. -/
private def CoinIndex (a l : V) : Prop :=
  ∃ i j, a = M.op i j ∧ M.Enc h.pairTable i j l

private theorem coin_left (a l m : V)
    (al : h.CoinIndex a l) (am : h.CoinIndex a m) : l = m := by
  obtain ⟨i,j,rfl,e⟩ := al
  obtain ⟨u,v,eq,f⟩ := am
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
  exact h.enc_val e f

private theorem coin_right (a b l : V)
    (al : h.CoinIndex a l) (bl : h.CoinIndex b l) : a = b := by
  obtain ⟨i,j,rfl,e⟩ := al
  obtain ⟨u,v,rfl,f⟩ := bl
  exact h.op_inj.mpr (h.enc_inj e f)

/-- At every price k, project the prefix cover onto precisely those
arrays for which all coding tapes are covered. -/
theorem coin_project (si : M.Sub I M.N) (cap : h.PrefixCap k h.tape O) :
    ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧
        ∀ t, M.E t h.tape → h.Read I t x → M.E t O := by
  obtain ⟨P,opn,ep⟩ := h.coin_core si cap
  refine ⟨P,⟨opn,h.cheap_iff.mpr ?_⟩,ep⟩
  intro n hn K ck B hb
  obtain ⟨m,hm,bound⟩ := h.dyadic_window_bound hn hn
  obtain ⟨F,ef⟩ := h.sep (h.space m M.two)
    (fun c => ∀ t, M.E t h.tape → M.Sub c t → M.E t O) (by unfold Sub; zf_form)
  have price := cap.2.2 m hm F fun c => (ef c).trans (and_congr h.space_iff Iff.rfl)
  refine h.dprice_iff.mp (h.match_price (h.df_cells hn ck) (h.df_nat hm)
    h.CoinIndex (by unfold CoinIndex Enc; zf_form) h.coin_left h.coin_right
    (fun _ a => ((hb _).mp a).1) ?_ price)
  intro a c ha fc agree
  refine (ef _).mpr ⟨h.space_iff.mpr fc,?_⟩
  intro t ht ct
  obtain ⟨x,fx,tx⟩ := h.read_array si ht
  have matchX : M.Matches a x := by
    intro i j v av
    have cell := (h.app_mem (h.space_iff.mp ((hb _).mp ha).1) av).1
    obtain ⟨i',j',hi,ni,nj,e⟩ := (ck _).mp cell
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    obtain ⟨l,_,enc,_⟩ := h.pair_table_total (si _ hi) ((h.nat_props hn).1 _ nj)
    have lm := bound i j ni nj l enc
    have cv := (agree _ _ cell lm ⟨i,j,rfl,enc⟩ v).mp av
    obtain ⟨r,_,xr,_⟩ := fx.2 _ hi
    exact ⟨r,xr,(tx _ hi _ xr _ _ enc v).mpr (ct _ cv)⟩
  have xp := ((hb _).mp ha).2 x (h.space_iff.mpr fx) matchX
  exact ((ep _).mp xp).2 t ht tx

end IU872.ZF.Ops.Model
