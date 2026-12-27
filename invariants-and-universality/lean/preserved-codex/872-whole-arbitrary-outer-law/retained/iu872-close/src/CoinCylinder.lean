import CoinInner

/-!
A positive closed set of tapes has a prefix whose good continuations
occupy a strict majority at every finer internal length. Use a spare bit
in the finite Markov bound so that ties at one half are also excluded.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
variable {n c m S H A B k p d T O Q : V}
include h

/-- The discarded extensions have at least half of the suffixes. They
cannot fit four copies into the suffix space. -/
private theorem cylinder_quarter (nm : M.Sub n m) (ds : M.Diff m n S)
    (fc : M.IsFun c n M.two) (dm : h.DFin m)
    (eh : ∀ a, M.E a H ↔ M.IsFun a m M.two ∧ M.Sub c a)
    (sa : M.Sub A H) (db : M.Diff H A B)
    (small : M.DPrice (M.succ M.zero) A H)
    {E : V} (ee : ∀ z, M.E z E ↔ M.E z (h.space S M.two) ∧ ∃ b, M.E b B ∧ M.Sub z b) :
    ¬ M.DPrice M.two E (h.space S M.two) := by
  have sm : M.Sub S m := fun _ e => ((ds _).mp e).1
  have dh := h.df_sub (h.df_space dm)
    (show M.Sub H (h.space m M.two) from fun _ e => h.space_iff.mpr ((eh _).mp e).1)
  obtain ⟨g,ig⟩ := h.coin_remaining dh sa db small
  obtain ⟨w,fw,ew⟩ := h.split_graph (X := M.two) nm ds
  let Y := h.space S M.two
  let U := h.prod (h.space M.two M.two) E
  let P := fun y u => ∃ a i b v z, M.App w (M.op c y) a ∧ M.App g a (M.op i b) ∧
    M.App w (M.op c z) b ∧ (∀ l, M.E l M.two → M.App v l i) ∧ u = M.op v z
  have tot (y) (hy : M.E y Y) : ∃ u, M.E u U ∧ P y u ∧ ∀ u', M.E u' U → P y u' → u' = u := by
    obtain ⟨a,_,wa,ua⟩ := fw.2 _ (h.op_mem.mpr ⟨h.space_iff.mpr fc,hy⟩)
    obtain ⟨_,_,fa,ca,_⟩ := (ew _ _ _).mp wa
    obtain ⟨u,hu,gu,uu⟩ := ig.1.2 _ ((eh _).mpr ⟨fa,ca⟩)
    obtain ⟨i,b,hi,hb,rfl⟩ := h.prod_iff.mp hu
    obtain ⟨fb,cb⟩ := (eh _).mp ((db _).mp hb).1
    obtain ⟨z,fz,zb⟩ := h.dyadic_restrict sm fb
    have ez := (ee _).mpr ⟨h.space_iff.mpr fz,b,hb,zb⟩
    obtain ⟨v,fv,ev⟩ := h.const_fun M.two hi
    refine ⟨_,h.op_mem.mpr ⟨h.space_iff.mpr fv,ez⟩,
      ⟨a,i,b,v,z,wa,gu,(ew _ _ _).mpr ⟨fc,fz,fb,cb,zb⟩,ev,rfl⟩,?_⟩
    rintro _ hu' ⟨a',i',b',v',z',wa',gu',wb',ev',rfl⟩
    have ea := ua _ wa'
    subst a'
    obtain ⟨ei,eb⟩ := h.op_inj.mp (uu _ gu')
    subst i' b'
    obtain ⟨_,fz',_,_,zb'⟩ := (ew _ _ _).mp wb'
    refine h.op_inj.mpr ⟨?_,h.dprice_sub_eq fz' fz fb zb' zb⟩
    have fv' := h.space_iff.mp (h.op_mem.mp hu').1
    apply h.fun_ext fv' fv
    intro l hl j lj
    exact h.app_unique fv' (ev' _ hl) lj ▸ ev _ hl
  obtain ⟨f,ff,ef⟩ := h.function Y U P (by unfold P; zf_form) tot
  have inj : M.Injects f Y U := by
    refine ⟨ff,?_⟩
    intro y y' u yu y'u
    obtain ⟨a,i,b,v,z,wa,gab,wb,ev,rfl⟩ := ((ef _ _).mp yu).2.2
    obtain ⟨a',i',b',v',z',wa',gab',wb',ev',eq⟩ := ((ef _ _).mp y'u).2.2
    obtain ⟨e1,e2⟩ := h.op_inj.mp eq
    subst v' z'
    have fv := h.space_iff.mp (h.op_mem.mp (h.app_mem ff yu).2).1
    have ei := h.app_unique fv (ev _ h.zero_bit) (ev' _ h.zero_bit)
    have eb := h.app_unique fw wb wb'
    subst i' b'
    have ea := ig.2 _ _ _ gab gab'
    subst a'
    obtain ⟨_,fy,fa,_,ya⟩ := (ew _ _ _).mp wa
    obtain ⟨_,fy',_,_,ya'⟩ := (ew _ _ _).mp wa'
    exact h.dprice_sub_eq fy fy' fa ya ya'
  intro cheap
  obtain ⟨r,ir⟩ := h.dprice_iff.mp cheap
  obtain ⟨t,ft,_⟩ := h.const_fun S h.zero_bit
  obtain ⟨u,hu,_⟩ := ff.2 _ (h.space_iff.mpr ft)
  obtain ⟨_,z,_,hz,_⟩ := h.prod_iff.mp hu
  obtain ⟨s,fs,es⟩ := h.const_fun (M.succ M.zero) h.zero_bit
  obtain ⟨v,fv,sv,v1⟩ := h.dprice_append fs h.one_bit
  obtain ⟨y,yv⟩ := h.coin_onto (h.df_space (h.df_sub dm sm)) inj ir _
    (h.op_mem.mpr ⟨h.space_iff.mpr fv,hz⟩)
  obtain ⟨_,i,_,v',_,_,_,_,ev,e⟩ := ((ef _ _).mp yv).2.2
  have eq := (h.op_inj.mp e).1
  subst v'
  exact h.succ_ne_zero ((h.app_unique fv v1 (ev _ h.one_bit)).trans
    (h.app_unique fv (ev _ h.zero_bit) (sv _ (es _ h.ord_next))))

private def CylinderFail (O n c m : V) : Prop :=
  M.Sub n m ∧ ∃ H A,
    (∀ f, M.E f H ↔ M.IsFun f m M.two ∧ M.Sub c f) ∧
    (∀ f, M.E f A ↔ M.E f H ∧ ∃ t, M.E t h.tape ∧ M.Sub f t ∧ ¬ M.E t O) ∧
    M.DPrice (M.succ M.zero) A H

/-- A common bound for the first failures, including at nonstandard
lengths. The induction is over an internal finite family. -/
private theorem cylinder_bound (hn : M.E n M.N) (db : h.DFin B)
    (fail : ∀ c, M.E c B → ∃ m, M.E m M.N ∧ h.CylinderFail O n c m) :
    ∃ d, M.E d M.N ∧ M.Sub n d ∧
      ∀ c, M.E c B → ∃ m, M.E m M.N ∧ M.Sub m d ∧ h.CylinderFail O n c m := by
  obtain ⟨r,_,er⟩ := h.graph B M.N (h.CylinderFail O n)
    (by unfold CylinderFail DPrice Bits Cross Injects IsFun Sub; zf_form)
  let P := fun U => M.Sub U B → ∃ d, M.E d M.N ∧ M.Sub n d ∧
    ∀ c, M.E c U → ∃ m, M.Sub m d ∧ M.App r c m
  have base : P M.zero := fun _ => ⟨n,hn,fun _ e => e,fun _ e => (h.empty e).elim⟩
  have step (U x W) (ih : P U) (_ : ¬ M.E x U) (ew : h.DAdd U x W) : P W := by
    intro sw
    obtain ⟨d,hd,nd,bd⟩ := ih (fun _ e => sw _ ((ew _).mpr (.inl e)))
    have hx := sw _ ((ew _).mpr (.inr rfl))
    obtain ⟨l,hl,fl⟩ := fail _ hx
    obtain ⟨a,ha,da,la⟩ := h.take_max hd hl
    refine ⟨a,ha,fun _ e => da _ (nd _ e),?_⟩
    intro c hc
    rcases (ew _).mp hc with hu|rfl
    · obtain ⟨m,md,rm⟩ := bd _ hu
      exact ⟨m,fun _ e => da _ (md _ e),rm⟩
    · exact ⟨l,la,(er _ _).mpr ⟨hx,hl,fl⟩⟩
  obtain ⟨d,hd,nd,bd⟩ := h.df_ind db P (by unfold P Sub; zf_form) base step (fun _ e => e)
  refine ⟨d,hd,nd,?_⟩
  intro c hc
  obtain ⟨m,md,cm⟩ := bd _ hc
  obtain ⟨_,hm,fm⟩ := (er _ _).mp cm
  exact ⟨m,hm,md,fm⟩

/-- Transfer a failure at length m to the remainder fiber at the
common length d. The suffix coordinates suffice for cancellation. -/
private theorem cylinder_bad {C : V} (fc : M.IsFun c n M.two)
    (nd : M.Sub n d) (dt : M.Diff d n T) (hd : M.E d M.N)
    (hm : M.E m M.N) (md : M.Sub m d) (fail : h.CylinderFail O n c m)
    (hit : ∃ t, M.E t h.tape ∧ M.Sub c t ∧ ¬ M.E t O)
    (near : ∀ x, M.E x O → ¬ M.E x Q → ∀ y, M.E y h.tape →
      ∀ a, M.IsFun a n M.two → M.Sub a x → M.Sub a y → M.E y O)
    (cert : ∀ y w, M.IsFun y T M.two → M.IsFun w d M.two → M.Sub c w → M.Sub y w →
      (∀ t, M.E t h.tape → M.Sub w t → M.E t Q) → M.E y C) :
    ¬ M.DPrice M.two C (h.space T M.two) := by
  obtain ⟨nm,H,A,eh,ea,small⟩ := fail
  obtain ⟨B,eb⟩ := h.sep H (fun a => ¬ M.E a A) (by zf_form)
  obtain ⟨S,ds⟩ := h.sep m (fun i => ¬ M.E i n) (by zf_form)
  obtain ⟨E,ee⟩ := h.sep (h.space S M.two) (fun z => ∃ b, M.E b B ∧ M.Sub z b)
    (by unfold Sub; zf_form)
  have st : M.Sub S T := by
    intro i e
    obtain ⟨im,ni⟩ := (ds _).mp e
    exact (dt _).mpr ⟨md _ im,ni⟩
  have dS := h.df_sub (h.df_nat hm) (show M.Sub S m from fun _ e => ((ds _).mp e).1)
  have dT := h.df_sub (h.df_nat hd) (show M.Sub T d from fun _ e => ((dt _).mp e).1)
  intro cap
  apply h.cylinder_quarter nm ds fc (h.df_nat hm) eh (fun _ e => ((ea _).mp e).1) eb small ee
  refine h.dprice_iff.mpr (h.dyadic_pullback dS dT st (fun _ e => ((ee _).mp e).1) ?_ cap)
  intro z y ez fy zy
  obtain ⟨w,fw,cw,yw⟩ := h.dyadic_patch nd dt fc fy
  apply cert _ _ fy fw cw yw
  obtain ⟨hz,b,hb,zb⟩ := (ee _).mp ez
  obtain ⟨bh,na⟩ := (eb _).mp hb
  obtain ⟨fb,cb⟩ := (eh _).mp bh
  have bw : M.Sub b w := by
    intro l e
    obtain ⟨i,v,im,_,rfl⟩ := fb.1 _ e
    by_cases en : M.E i n
    · obtain ⟨a,_,ca,_⟩ := fc.2 _ en
      obtain rfl := h.app_unique fb e (cb _ ca : M.App b i a)
      exact cw _ ca
    · obtain ⟨a,_,za,_⟩ := (h.space_iff.mp hz).2 _ ((ds _).mpr ⟨im,en⟩)
      obtain rfl := h.app_unique fb e (zb _ za : M.App b i a)
      exact yw _ (zy _ za)
  intro t ht wt
  have to' : M.E t O := Classical.byContradiction fun nt =>
    na ((ea _).mpr ⟨bh,t,ht,fun _ e => wt _ (bw _ e),nt⟩)
  obtain ⟨a,ha,ca,na'⟩ := hit
  exact Classical.byContradiction fun nq =>
    na' (near _ to' nq _ ha _ fc (fun _ e => wt _ (cw _ e)) ca)

private theorem cylinder_markov (hn : M.E n M.N) (hk : M.E k M.N) (sum : M.AddTrace k M.two p)
    (eb : ∀ c, M.E c B ↔ M.E c (h.space n M.two) ∧ ∃ t, M.E t h.tape ∧ M.Sub c t ∧ ¬ M.E t O)
    (cq : h.PrefixCap p h.tape Q)
    (near : ∀ x, M.E x O → ¬ M.E x Q → ∀ y, M.E y h.tape →
      ∀ a, M.IsFun a n M.two → M.Sub a x → M.Sub a y → M.E y O)
    (fail : ∀ c, M.E c B → ∃ m, M.E m M.N ∧ h.CylinderFail O n c m) :
    M.DPrice k B (h.space n M.two) := by
  let X := h.space n M.two
  have sb : M.Sub B X := fun _ e => ((eb _).mp e).1
  have dx := h.df_space (h.df_nat hn)
  obtain ⟨d,hd,nd,bound⟩ := h.cylinder_bound hn (h.df_sub dx sb) fail
  obtain ⟨T,dt⟩ := h.sep d (fun i => ¬ M.E i n) (by zf_form)
  let Y := h.space T M.two
  have dy := h.df_space (h.df_sub (h.df_nat hd)
    (show M.Sub T d from fun _ e => ((dt _).mp e).1))
  obtain ⟨F,ef⟩ := h.sep (h.space d M.two)
    (fun w => ∀ t, M.E t h.tape → M.Sub w t → M.E t Q) (by unfold Sub; zf_form)
  have price := cq.2.2 _ hd F (fun w => by rw [ef,h.space_iff])
  obtain ⟨R,sr,er⟩ := h.graph X Y
    (fun c y => ∃ w, M.E w F ∧ M.Sub c w ∧ M.Sub y w) (by unfold Sub; zf_form)
  have cap : M.DPrice p R (h.prod X Y) := by
    refine h.split_price nd dt sr ?_ price
    intro c y v cy fv cv yv
    obtain ⟨hc,hy,w,ew,cw,yw⟩ := (er _ _).mp cy
    have fw := h.space_iff.mp ((ef _).mp ew).1
    exact h.split_eq dt (h.space_iff.mp hc) (h.space_iff.mp hy) fw fv cw yw cv yv ▸ ew
  obtain ⟨y,fy,_⟩ := h.const_fun T h.zero_bit
  refine h.match_markov dx dy hk (h.ind.2 _ (h.ind.2 _ h.ind.1)) sum sb sr cap ?_
    ⟨y,h.space_iff.mpr fy⟩
  intro c hc C ec
  obtain ⟨m,hm,md,fm⟩ := bound _ hc
  obtain ⟨cx,hit⟩ := (eb _).mp hc
  refine h.cylinder_bad (h.space_iff.mp cx) nd dt hd hm md fm hit near ?_
  intro u w fu fw cw uw all
  have uy := h.space_iff.mpr fu
  exact (ec _).mpr ⟨uy,(er _ _).mpr ⟨cx,uy,w,(ef _).mpr ⟨h.space_iff.mpr fw,all⟩,cw,uw⟩⟩

/-- Transfer the square approximation on all rows to a prefix
approximation of tapes, using uniqueness of the code in this case. -/
theorem coin_approx_prefix (so : M.Sub O h.tape)
    (opn : ∀ t, M.E t O → ∃ l c, M.E l M.N ∧ M.IsFun c l M.two ∧ M.Sub c t ∧
      ∀ u, M.E u h.tape → M.Sub c u → M.E u O)
    (hk : M.E k M.N) :
    ∃ n Q, M.E n M.N ∧ h.PrefixCap k h.tape Q ∧
      ∀ x, M.E x O → ¬ M.E x Q → ∀ y, M.E y h.tape →
        ∀ c, M.IsFun c n M.two → M.Sub c x → M.Sub c y → M.E y O := by
  have si : M.Sub M.N M.N := fun _ e => e
  obtain ⟨U,ou,eu⟩ := h.coin_core si so opn
  obtain ⟨m,A,hm,ca,_,near⟩ := h.coin_approx_open si ou hk
  obtain ⟨n,hn,bound⟩ := h.dyadic_window_bound hm hm
  obtain ⟨Q,cq,eq⟩ := h.coin_lift si ca
  refine ⟨n,Q,hn,cq,?_⟩
  intro x xo nq y hy a fa ax ay
  have hx := so _ xo
  obtain ⟨u,fu,xu⟩ := h.read_array si hx
  obtain ⟨v,fv,yv⟩ := h.read_array si hy
  have hu := h.space_iff.mpr fu
  have uu := (eu _).mpr ⟨hu,fun _ ht tu => h.coin_full_unique hx ht hu xu tu ▸ xo⟩
  have ua : ¬ M.E u A := fun e => nq ((eq _).mpr ⟨hx,u,e,xu⟩)
  suffices vu : M.E v U from ((eu _).mp vu).2 _ hy yv
  apply near _ uu ua _ (h.space_iff.mpr fv)
  intro i j hi im jm r s ur vs w
  obtain ⟨l,_,enc,_⟩ := h.pair_table_total hi ((h.nat_props hm).1 _ jm)
  obtain ⟨b,_,ab,_⟩ := fa.2 _ (bound _ _ im jm l enc)
  have xb : M.App x l b := ax _ ab
  have yb : M.App y l b := ay _ ab
  refine (xu _ hi _ ur _ _ enc w).trans (Iff.trans ?_ (yv _ hi _ vs _ _ enc w).symm)
  exact ⟨fun xw => h.app_unique (h.space_iff.mp hx) xb xw ▸ yb,
    fun yw => h.app_unique (h.space_iff.mp hy) yb yw ▸ xb⟩

/-- Pricing a bank of prefixes pays for all tapes extending the bank. -/
theorem coin_prefix_price (hn : M.E n M.N) (sh : M.Sub H (h.space n M.two))
    (cap : M.DPrice k H (h.space n M.two)) :
    ∃ P, h.PrefixCap k h.tape P ∧ ∀ x, M.E x h.tape → ∀ a, M.E a H → M.Sub a x → M.E x P := by
  obtain ⟨P,ep⟩ := h.sep h.tape (fun x => ∃ a, M.E a H ∧ M.Sub a x) (by unfold Sub; zf_form)
  refine ⟨P,⟨fun _ e => ((ep _).mp e).1,?_,?_⟩,fun _ hx a ha ax => (ep _).mpr ⟨hx,a,ha,ax⟩⟩
  · intro x xp
    obtain ⟨_,a,ha,ax⟩ := (ep _).mp xp
    exact ⟨n,a,hn,h.space_iff.mp (sh _ ha),ax,fun _ hy ay => (ep _).mpr ⟨hy,a,ha,ay⟩⟩
  intro m hm B eb
  refine h.match_price (h.df_nat hm) (h.df_nat hn) (fun i j => i = j) (by zf_form)
    (fun _ _ _ e f => e.symm.trans f) (fun _ _ _ e f => e.trans f.symm)
    (fun _ e => h.space_iff.mpr ((eb _).mp e).1) ?_ cap
  intro b a hb fa agree
  obtain ⟨fb,inside⟩ := (eb _).mp hb
  obtain ⟨T,dt⟩ := h.sep M.N (fun i => ¬ M.E i m) (by zf_form)
  obtain ⟨r,fr,_⟩ := h.const_fun T h.zero_bit
  obtain ⟨s,fs,bs,_⟩ := h.dyadic_patch (h.nat_props hm).1 dt fb fr
  obtain ⟨D,dd⟩ := h.sep M.N (fun i => ¬ M.E i n) (by zf_form)
  have sub : M.Sub D M.N := fun _ e => ((dd _).mp e).1
  obtain ⟨u,fu,us⟩ := h.dyadic_restrict sub fs
  obtain ⟨x,fx,ax,ux⟩ := h.dyadic_patch (h.nat_props hn).1 dd fa fu
  have bx : M.Sub b x := by
    intro l e
    obtain ⟨i,v,im,_,rfl⟩ := fb.1 _ e
    by_cases en : M.E i n
    · exact ax _ ((agree i i im en rfl v).mp e)
    · obtain ⟨w,_,uw,_⟩ := fu.2 _ ((dd _).mpr ⟨(h.nat_props hm).1 _ im,en⟩)
      obtain rfl := h.app_unique fs (bs _ e : M.App s i v) (us _ uw : M.App s i w)
      exact ux _ uw
  obtain ⟨_,c,hc,cx⟩ := (ep _).mp (inside _ (h.space_iff.mpr fx) bx)
  exact h.dprice_sub_eq (h.space_iff.mp (sh _ hc)) fa fx cx ax ▸ hc

/-- Above one prefix, at every finer length, a strict majority of
extensions have a branch through the positive closed set. -/
theorem coin_cylinder (pos : h.CoinPositive O) :
    ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧
      ∀ m, M.E m M.N → M.Sub n m → ∀ H B,
        (∀ f, M.E f H ↔ M.IsFun f m M.two ∧ M.Sub c f) →
        (∀ f, M.E f B ↔ M.E f H ∧ ∃ t, M.E t h.tape ∧ M.Sub f t ∧ ¬ M.E t O) →
        ¬ M.DPrice (M.succ M.zero) B H := by
  obtain ⟨so,opn,k,hk,big⟩ := pos
  obtain ⟨p,hp,sum,_⟩ := h.add_total hk (h.ind.2 _ (h.ind.2 _ h.ind.1))
  obtain ⟨n,Q,hn,cq,near⟩ := h.coin_approx_prefix so opn hp
  obtain ⟨B,eb⟩ := h.sep (h.space n M.two)
    (fun c => ∃ t, M.E t h.tape ∧ M.Sub c t ∧ ¬ M.E t O) (by unfold Sub; zf_form)
  have sb : M.Sub B (h.space n M.two) := fun _ e => ((eb _).mp e).1
  apply Classical.byContradiction
  intro no
  have fail (c) (hc : M.E c B) : ∃ m, M.E m M.N ∧ h.CylinderFail O n c m := by
    apply Classical.byContradiction
    intro none
    refine no ⟨n,c,hn,h.space_iff.mp (sb _ hc),?_⟩
    intro m hm nm H A eh ea cheap
    exact none ⟨m,hm,nm,H,A,eh,ea,cheap⟩
  have cap := h.cylinder_markov hn hk sum eb cq near fail
  obtain ⟨P,cp,cover⟩ := h.coin_prefix_price hn sb cap
  obtain ⟨t,ht,nt,np⟩ := big _ cp
  obtain ⟨a,fa,at'⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp ht)
  exact np (cover _ ht _ ((eb _).mpr ⟨h.space_iff.mpr fa,t,ht,at',nt⟩) at')

end IU872.ZF.Ops.Model
