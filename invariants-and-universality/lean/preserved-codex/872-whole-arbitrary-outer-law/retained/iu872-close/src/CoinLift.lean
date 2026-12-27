import CoinProject

/-!
Pull back an array cover to its set of binary codes. An internal bound
on all positions decoded from a prefix lets us use the same finite price
test. The reverse open-set construction needs no price hypothesis.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I O k n m x c L a : V}
set_option maxHeartbeats 2500000

include h in
private theorem lift_zero_price {B X : V} (sub : M.Sub B X) : M.DPrice M.zero B X := by
  let Q := fun i b => ∃ z, i = M.op z b
  have tot (i) (hi : M.E i (h.prod (h.space M.zero M.two) B)) :
      ∃ b, M.E b X ∧ Q i b ∧ ∀ d, M.E d X → Q i d → d = b := by
    obtain ⟨z,b,_,hb,rfl⟩ := h.prod_iff.mp hi
    exact ⟨b,sub _ hb,⟨z,rfl⟩,fun _ _ ⟨_,e⟩ => (h.op_inj.mp e).2.symm⟩
  obtain ⟨g,fg,eg⟩ := h.function _ _ Q (by unfold Q; zf_form) tot
  refine h.dprice_iff.mpr ⟨g,fg,?_⟩
  intro i j b u v
  obtain ⟨hi,_,a,rfl⟩ := (eg _ _).mp u
  obtain ⟨hj,_,c,rfl⟩ := (eg _ _).mp v
  have fa := h.space_iff.mp (h.op_mem.mp hi).1
  have fc := h.space_iff.mp (h.op_mem.mp hj).1
  exact h.op_inj.mpr ⟨h.fun_ext fa fc (fun _ e => (h.empty e).elim),rfl⟩

/-- The arrays with all codes in a given prefix-open set form a square-open set. -/
theorem coin_core (si : M.Sub I M.N) (sub : M.Sub O h.tape)
    (opn : ∀ t, M.E t O → ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧ M.Sub c t ∧
      ∀ u, M.E u h.tape → M.Sub c u → M.E u O) :
    ∃ P, M.SquareOpen I (h.space I h.tape) P ∧
      ∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧
        ∀ t, M.E t h.tape → h.Read I t x → M.E t O := by
  have cap : h.PrefixCap M.zero h.tape O := by
    refine ⟨sub,opn,?_⟩
    intro n _ B hb
    exact h.lift_zero_price (fun _ e => h.space_iff.mpr ((hb _).mp e).1)
  obtain ⟨P,cp,ep⟩ := h.coin_project si cap
  exact ⟨P,cp.1,ep⟩

private theorem lift_bound (hn : M.E n M.N) :
    ∃ m, M.E m M.N ∧ ∀ i j l, M.E l n → M.Enc h.pairTable i j l → M.E i m ∧ M.E j m := by
  let P := fun n => ∃ m, M.E m M.N ∧ ∀ i j l, M.E l n →
    M.Enc h.pairTable i j l → M.E i m ∧ M.E j m
  refine h.nat_ind P (by unfold P Enc; zf_form)
    ⟨_,h.ind.1,fun _ _ _ e => (h.empty e).elim⟩ ?_ hn
  rintro l hl ⟨m,hm,ih⟩
  obtain ⟨a,b,enc,unique⟩ := h.unpair_total hl
  obtain ⟨ha,hb,_⟩ := (h.pairTable_spec _ _ _).mp enc
  obtain ⟨u,hu,au,bu⟩ := h.take_max (h.ind.2 _ ha) (h.ind.2 _ hb)
  obtain ⟨v,hv,mv,uv⟩ := h.take_max hm hu
  refine ⟨v,hv,?_⟩
  intro i j r hr e
  rcases h.succ.mp hr with old | rfl
  · obtain ⟨im,jm⟩ := ih _ _ _ old e
    exact ⟨mv _ im,mv _ jm⟩
  · obtain ⟨rfl,rfl⟩ := unique _ _ e
    exact ⟨uv _ (au _ h.ord_next),uv _ (bu _ h.ord_next)⟩

private def LiftCell (l a : V) : Prop :=
  ∃ i j, a = M.op i j ∧ M.Enc h.pairTable i j l

private theorem lift_left (l a b : V)
    (la : h.LiftCell l a) (lb : h.LiftCell l b) : a = b := by
  obtain ⟨i,j,rfl,e⟩ := la
  obtain ⟨u,v,rfl,f⟩ := lb
  exact h.op_inj.mpr (h.enc_inj e f)

private theorem lift_right (l m a : V)
    (la : h.LiftCell l a) (ma : h.LiftCell m a) : l = m := by
  obtain ⟨i,j,rfl,e⟩ := la
  obtain ⟨u,v,eq,f⟩ := ma
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
  exact h.enc_val e f

/-- Splice the given prefix onto a code of the array. Agreement on the
matched coordinates makes this a code of the very same array. -/
private theorem lift_extend (hn : M.E n M.N)
    (bound : ∀ i j l, M.E l n → M.Enc h.pairTable i j l → M.E i m ∧ M.E j m)
    (cl : M.Cells I m L) (fc : M.IsFun c n M.two)
    (fx : M.IsFun x I h.tape) (ax : M.Matches a x)
    (agree : ∀ l d, M.E l n → M.E d L → h.LiftCell l d → ∀ v, M.App c l v ↔ M.App a d v) :
    ∃ w, M.E w h.tape ∧ M.Sub c w ∧ h.Read I w x := by
  obtain ⟨t,ht,tx⟩ := h.write_array fx
  obtain ⟨T,diff⟩ := h.sep M.N (fun l => ¬ M.E l n) (by zf_form)
  have st : M.Sub T M.N := fun _ e => ((diff _).mp e).1
  obtain ⟨u,fu,ut⟩ := h.dyadic_restrict st (h.space_iff.mp ht)
  obtain ⟨w,fw,cw,uw⟩ := h.dyadic_patch (h.nat_props hn).1 diff fc fu
  refine ⟨w,h.space_iff.mpr fw,cw,?_⟩
  intro i hi r xr j l enc v
  have fr := h.space_iff.mp (h.app_mem fx xr).2
  have hl := ((h.pairTable_spec _ _ _).mp enc).2.2.1
  have shared : ∃ b, M.App r j b ∧ M.App w l b := by
    by_cases ln : M.E l n
    · obtain ⟨im,jm⟩ := bound _ _ _ ln enc
      have cell := (cl _).mpr ⟨i,j,hi,im,jm,rfl⟩
      obtain ⟨b,_,cb,_⟩ := fc.2 _ ln
      obtain ⟨s,xs,sb⟩ := ax i j b ((agree l _ ln cell ⟨i,j,rfl,enc⟩ b).mp cb)
      exact ⟨b,h.app_unique fx xs xr ▸ sb,cw _ cb⟩
    · obtain ⟨b,_,ub,_⟩ := fu.2 _ ((diff _).mpr ⟨hl,ln⟩)
      exact ⟨b,(tx _ hi _ xr _ _ enc b).mpr (ut _ ub),uw _ ub⟩
  obtain ⟨b,rb,wb⟩ := shared
  exact ⟨fun rv => h.app_unique fr rb rv ▸ wb,fun wv => h.app_unique fw wb wv ▸ rb⟩

/-- The set of all codes of an array cover has the same price bound. -/
theorem coin_lift (si : M.Sub I M.N) (co : M.CostCover I (h.space I h.tape) k O) :
    ∃ P, h.PrefixCap k h.tape P ∧
      ∀ t, M.E t P ↔ M.E t h.tape ∧ ∃ x, M.E x O ∧ h.Read I t x := by
  obtain ⟨P,ep⟩ := h.sep h.tape (fun t => ∃ x, M.E x O ∧ h.Read I t x)
    (by unfold Read Enc; zf_form)
  refine ⟨P,⟨fun _ e => ((ep _).mp e).1,?_,?_⟩,ep⟩
  · intro t tp
    obtain ⟨ht,x,xo,tx⟩ := (ep _).mp tp
    obtain ⟨n,hn,inside⟩ := h.take_neighborhood co.1 xo
    obtain ⟨m,hm,bound⟩ := h.dyadic_window_bound hn hn
    obtain ⟨c,fc,ct⟩ := h.dyadic_restrict (h.nat_props hm).1 (h.space_iff.mp ht)
    refine ⟨m,c,hm,fc,ct,?_⟩
    intro u hu cu
    obtain ⟨y,fy,uy⟩ := h.read_array si hu
    refine (ep _).mpr ⟨hu,y,inside y (h.space_iff.mpr fy) ?_,uy⟩
    intro i j hi ni nj r s xr ys v
    obtain ⟨l,_,enc,_⟩ := h.pair_table_total (si _ hi) ((h.nat_props hn).1 _ nj)
    obtain ⟨b,_,cb,_⟩ := fc.2 _ (bound i j ni nj l enc)
    have tb : M.App t l b := ct _ cb
    have ub : M.App u l b := cu _ cb
    refine (tx _ hi _ xr _ _ enc v).trans (Iff.trans ?_ (uy _ hi _ ys _ _ enc v).symm)
    exact ⟨fun tv => h.app_unique (h.space_iff.mp ht) tb tv ▸ ub,
      fun uv => h.app_unique (h.space_iff.mp hu) ub uv ▸ tb⟩
  · intro n hn B hb
    obtain ⟨m,hm,bound⟩ := h.lift_bound hn
    obtain ⟨L,cl⟩ := h.cells_exist I m
    obtain ⟨F,ef⟩ := h.inside_exists (h.space L M.two) (h.space I h.tape) O
    have price := h.dprice_iff.mpr (h.cheap_iff.mp co.2 m hm L cl F ef)
    refine h.match_price (h.df_nat hn) (h.df_cells hm cl) h.LiftCell
      (by unfold LiftCell Enc; zf_form) h.lift_left h.lift_right
      (fun _ e => h.space_iff.mpr ((hb _).mp e).1) ?_ price
    intro c a hc fa agree
    obtain ⟨fc,inside⟩ := (hb _).mp hc
    refine (ef _).mpr ⟨h.space_iff.mpr fa,?_⟩
    intro x hx ax
    obtain ⟨w,hw,cw,wx⟩ := h.lift_extend hn bound cl fc (h.space_iff.mp hx) ax agree
    obtain ⟨_,y,yo,wy⟩ := (ep _).mp (inside _ hw cw)
    have eq := h.read_unique si (h.space_iff.mp (co.1.1 _ yo)) (h.space_iff.mp hx) wy wx
    exact eq ▸ yo

end IU872.ZF.Ops.Model
