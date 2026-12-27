import Shell872

/-!
Internal computations on total numerical graphs. Each construction assembles its
graph by finitary separation and invokes the corresponding archived recursion
rule. The two inductions on computation traces range over the model's naturals.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {f g s a n v w j k x : V}

set_option maxHeartbeats 2000000

theorem cone_enc_inj {b c d : V} (e : M.Enc h.pairTable a b k)
    (e' : M.Enc h.pairTable c d k) : a = c ∧ b = d := by
  obtain ⟨_,_,_,u⟩ := h.unpair_total ((h.pairTable_spec _ _ _).mp e).2.2.1
  exact ⟨(u _ _ e).1.trans (u _ _ e').1.symm,(u _ _ e).2.trans (u _ _ e').2.symm⟩

theorem cone_enc_val {b : V} (e : M.Enc h.pairTable a b j)
    (e' : M.Enc h.pairTable a b k) : j = k := by
  obtain ⟨ha,hb,_⟩ := (h.pairTable_spec _ _ _).mp e
  obtain ⟨_,_,_,u⟩ := h.pair_table_total ha hb
  exact (u _ e).trans (u _ e').symm

include h in
theorem cone_partial (hf : M.IsFun f M.N M.N) : M.Partial f :=
  ⟨hf.1, fun _ _ _ u v => h.app_unique hf u v⟩

theorem prim_zero (s : V) (fg : M.IsFun g M.N M.N) (av : M.App g a v) :
    M.PrimTrace h.pairTable g s a M.zero v := by
  have hv := (h.app_mem fg av).2
  obtain ⟨t,ft,et⟩ := h.function (M.succ M.zero) M.N (fun _ z => z = v) (by zf_form)
    (fun _ _ => ⟨_,hv,rfl,fun _ _ e => e⟩)
  have tz := (et _ _).mpr ⟨h.ord_next,hv,rfl⟩
  exact ⟨t,ft,tz,⟨v,av,tz⟩,fun _ hi => (h.empty hi).elim⟩

theorem prim_step (fs : M.IsFun s M.N M.N) (tv : M.PrimTrace h.pairTable g s a n v)
    (ej : M.Enc h.pairTable n v j) (ek : M.Enc h.pairTable a j k) (sw : M.App s k w) :
    M.PrimTrace h.pairTable g s a (M.succ n) w := by
  obtain ⟨t,ft,tn,⟨u,gu,tu⟩,rt⟩ := tv
  obtain ⟨b,fb,bw,sub⟩ := h.extend_trace ft (h.app_mem fs sw).2
  refine ⟨b,fb,bw,⟨u,gu,sub _ _ tu⟩,?_⟩
  intro i hi
  rcases h.succ.mp hi with hi|rfl
  · obtain ⟨c,d,e,l,tc,ed,ee,sl,tl⟩ := rt _ hi
    exact ⟨c,d,e,l,sub _ _ tc,ed,ee,sl,sub _ _ tl⟩
  · exact ⟨v,j,k,w,sub _ _ tn,ej,ek,sw,bw⟩

theorem prim_total (fg : M.IsFun g M.N M.N) (fs : M.IsFun s M.N M.N)
    (ha : M.E a M.N) (hn : M.E n M.N) :
    ∃ v, M.E v M.N ∧ M.PrimTrace h.pairTable g s a n v := by
  refine h.nat_ind (fun n => ∃ v, M.E v M.N ∧ M.PrimTrace h.pairTable g s a n v)
    (by unfold PrimTrace Enc; zf_form) ?_ ?_ hn
  · obtain ⟨v,hv,av,_⟩ := fg.2 _ ha
    exact ⟨v,hv,h.prim_zero s fg av⟩
  · rintro i hi ⟨v,hv,tv⟩
    obtain ⟨j,hj,ej,_⟩ := h.pair_table_total hi hv
    obtain ⟨k,hk,ek,_⟩ := h.pair_table_total ha hj
    obtain ⟨w,hw,sw,_⟩ := fs.2 _ hk
    exact ⟨w,hw,h.prim_step fs tv ej ek sw⟩

theorem prim_unique (fg : M.IsFun g M.N M.N) (fs : M.IsFun s M.N M.N)
    (hn : M.E n M.N) (tv : M.PrimTrace h.pairTable g s a n v)
    (tw : M.PrimTrace h.pairTable g s a n w) : v = w := by
  obtain ⟨t,ft,tn,⟨c,gc,tc⟩,rt⟩ := tv
  obtain ⟨b,fb,bn,⟨d,gd,bd⟩,rb⟩ := tw
  let p := fun i => M.E i (M.succ n) → ∀ u y, M.App t i u → M.App b i y → u = y
  refine h.nat_ind p (by unfold p; zf_form) ?_ ?_ hn h.ord_next _ _ tn bn
  · intro _ u y tu by'
    exact (h.app_unique ft tu tc).trans ((h.app_unique fg gc gd).trans (h.app_unique fb bd by'))
  · intro i _ ih hi u y tu by'
    have le := h.ord_prev hn hi
    obtain ⟨l,j,k,r,tl,ej,ek,sr,tr⟩ := rt _ le
    obtain ⟨m,j',k',r',bm,ej',ek',sr',br'⟩ := rb _ le
    obtain rfl := ih (h.succ.mpr (.inl le)) _ _ tl bm
    obtain rfl := h.cone_enc_val ej ej'
    obtain rfl := h.cone_enc_val ek ek'
    exact (h.app_unique ft tu tr).trans ((h.app_unique fs sr sr').trans (h.app_unique fb br' by'))

variable {o : V}

private theorem initial_rt (o : V) (ff : M.IsFun f M.N M.N) (i : M.Initial h.pairTable f) :
    (M.IsFun f M.N M.N ∧ h.TuringLe f o) :=
  ⟨ff,fun _ hc _ => hc f (h.cone_partial ff) (.inl i)⟩

private theorem binary_rt (hf : M.IsFun f M.N M.N ∧ h.TuringLe f o)
    (hg : M.IsFun g M.N M.N ∧ h.TuringLe g o) (fs : M.IsFun s M.N M.N)
    (r : M.BinaryRule h.pairTable f g s) : (M.IsFun s M.N M.N ∧ h.TuringLe s o) :=
  ⟨fs,fun C hc ho => hc s (h.cone_partial fs)
    (.inr (.inl ⟨f,g,hf.2 C hc ho,hg.2 C hc ho,r⟩))⟩

theorem rec_zero (o : V) :
    ∃ f, (M.IsFun f M.N M.N ∧ h.TuringLe f o) ∧ ∀ i, M.E i M.N → M.App f i M.zero := by
  obtain ⟨f,ff,ef⟩ := h.function M.N M.N (fun _ j => j = M.zero) (by zf_form)
    (fun _ _ => ⟨_,h.ind.1,rfl,fun _ _ e => e⟩)
  have z (i) (hi : M.E i M.N) : M.App f i M.zero := (ef _ _).mpr ⟨hi,h.ind.1,rfl⟩
  refine ⟨f,h.initial_rt o ff (.inl ?_),z⟩
  exact fun i j hi => ⟨fun e => h.app_unique ff e (z i hi),fun e => e.symm ▸ z i hi⟩

theorem rec_succ (o : V) :
    ∃ f, (M.IsFun f M.N M.N ∧ h.TuringLe f o) ∧ ∀ i, M.E i M.N → M.App f i (M.succ i) := by
  obtain ⟨f,ff,ef,_⟩ := h.succ_iter
  refine ⟨f,h.initial_rt o ff (.inr (.inl ?_)),ef⟩
  exact fun i j hi => ⟨fun e => h.app_unique ff e (ef i hi),fun e => e.symm ▸ ef i hi⟩

theorem rec_left (o : V) :
    ∃ f, (M.IsFun f M.N M.N ∧ h.TuringLe f o) ∧ ∀ {i j k}, M.Enc h.pairTable i j k → M.App f k i := by
  let p := fun i j => ∃ k, M.Enc h.pairTable j k i
  have tot (i) (hi : M.E i M.N) :
      ∃ j, M.E j M.N ∧ p i j ∧ ∀ l, M.E l M.N → p i l → l = j := by
    obtain ⟨j,k,e,u⟩ := h.unpair_total hi
    exact ⟨j,((h.pairTable_spec _ _ _).mp e).1,⟨k,e⟩,
      fun _ _ ⟨_,d⟩ => (u _ _ d).1⟩
  obtain ⟨f,ff,ef⟩ := h.function M.N M.N p (by unfold p Enc; zf_form) tot
  have left {i j k} (e : M.Enc h.pairTable i j k) : M.App f k i := by
    obtain ⟨hi,_,hk,_⟩ := (h.pairTable_spec _ _ _).mp e
    exact (ef _ _).mpr ⟨hk,hi,j,e⟩
  refine ⟨f,h.initial_rt o ff (.inr (.inr (.inl ?_))),@left⟩
  exact fun _ _ _ => ⟨fun a => ((ef _ _).mp a).2.2,fun ⟨_,e⟩ => left e⟩

theorem rec_right (o : V) :
    ∃ f, (M.IsFun f M.N M.N ∧ h.TuringLe f o) ∧ ∀ {i j k}, M.Enc h.pairTable i j k → M.App f k j := by
  let p := fun i j => ∃ k, M.Enc h.pairTable k j i
  have tot (i) (hi : M.E i M.N) :
      ∃ j, M.E j M.N ∧ p i j ∧ ∀ l, M.E l M.N → p i l → l = j := by
    obtain ⟨k,j,e,u⟩ := h.unpair_total hi
    exact ⟨j,((h.pairTable_spec _ _ _).mp e).2.1,⟨k,e⟩,
      fun _ _ ⟨_,d⟩ => (u _ _ d).2⟩
  obtain ⟨f,ff,ef⟩ := h.function M.N M.N p (by unfold p Enc; zf_form) tot
  have right {i j k} (e : M.Enc h.pairTable i j k) : M.App f k j := by
    obtain ⟨_,hj,hk,_⟩ := (h.pairTable_spec _ _ _).mp e
    exact (ef _ _).mpr ⟨hk,hj,i,e⟩
  refine ⟨f,h.initial_rt o ff (.inr (.inr (.inr ?_))),@right⟩
  exact fun _ _ _ => ⟨fun a => ((ef _ _).mp a).2.2,fun ⟨_,e⟩ => right e⟩

theorem rec_pair (hf : M.IsFun f M.N M.N ∧ h.TuringLe f o)
    (hg : M.IsFun g M.N M.N ∧ h.TuringLe g o) :
    ∃ t, (M.IsFun t M.N M.N ∧ h.TuringLe t o) ∧
      ∀ {i a b c}, M.App f i a → M.App g i b → M.Enc h.pairTable a b c → M.App t i c := by
  let p := fun i v => ∃ a b, M.App f i a ∧ M.App g i b ∧ M.Enc h.pairTable a b v
  have tot (i) (hi : M.E i M.N) :
      ∃ v, M.E v M.N ∧ p i v ∧ ∀ w, M.E w M.N → p i w → w = v := by
    obtain ⟨a,ha,fa,ua⟩ := hf.1.2 _ hi
    obtain ⟨b,hb,gb,ub⟩ := hg.1.2 _ hi
    obtain ⟨v,hv,e,u⟩ := h.pair_table_total ha hb
    refine ⟨v,hv,⟨a,b,fa,gb,e⟩,?_⟩
    rintro w _ ⟨c,d,fc,gd,ew⟩
    obtain rfl := ua _ fc
    obtain rfl := ub _ gd
    exact u _ ew
  obtain ⟨t,ft,et⟩ := h.function M.N M.N p (by unfold p Enc; zf_form) tot
  have out {i a b c} (fa : M.App f i a) (gb : M.App g i b) (e : M.Enc h.pairTable a b c) :
      M.App t i c := (et _ _).mpr ⟨(h.app_mem hf.1 fa).1,
        ((h.pairTable_spec _ _ _).mp e).2.2.1,a,b,fa,gb,e⟩
  refine ⟨t,h.binary_rt hf hg ft (.inl ?_),@out⟩
  exact fun _ _ => ⟨fun a => ((et _ _).mp a).2.2,fun ⟨_,_,fa,gb,e⟩ => out fa gb e⟩

theorem rec_comp (hf : M.IsFun f M.N M.N ∧ h.TuringLe f o)
    (hg : M.IsFun g M.N M.N ∧ h.TuringLe g o) :
    ∃ t, (M.IsFun t M.N M.N ∧ h.TuringLe t o) ∧ ∀ {i a b}, M.App g i a → M.App f a b → M.App t i b := by
  let p := fun i v => ∃ a, M.App g i a ∧ M.App f a v
  have tot (i) (hi : M.E i M.N) :
      ∃ v, M.E v M.N ∧ p i v ∧ ∀ w, M.E w M.N → p i w → w = v := by
    obtain ⟨a,ha,ga,ua⟩ := hg.1.2 _ hi
    obtain ⟨v,hv,fv,uv⟩ := hf.1.2 _ ha
    refine ⟨v,hv,⟨a,ga,fv⟩,?_⟩
    rintro w _ ⟨b,gb,fw⟩
    exact uv _ (ua _ gb ▸ fw)
  obtain ⟨t,ft,et⟩ := h.function M.N M.N p (by unfold p; zf_form) tot
  have out {i a b} (ga : M.App g i a) (fb : M.App f a b) : M.App t i b :=
    (et _ _).mpr ⟨(h.app_mem hg.1 ga).1,(h.app_mem hf.1 fb).2,a,ga,fb⟩
  refine ⟨t,h.binary_rt hf hg ft (.inr (.inl ?_)),@out⟩
  exact fun _ _ => ⟨fun a => ((et _ _).mp a).2.2,fun ⟨_,ga,fb⟩ => out ga fb⟩

theorem rec_prim (hf : M.IsFun f M.N M.N ∧ h.TuringLe f o)
    (hg : M.IsFun g M.N M.N ∧ h.TuringLe g o) :
    ∃ t, (M.IsFun t M.N M.N ∧ h.TuringLe t o) ∧
      (∀ {a k v}, M.Enc h.pairTable a M.zero k → M.App f a v → M.App t k v) ∧
      ∀ {a n k v j l w m}, M.Enc h.pairTable a n k → M.App t k v → M.Enc h.pairTable n v j →
        M.Enc h.pairTable a j l → M.App g l w → M.Enc h.pairTable a (M.succ n) m → M.App t m w := by
  let p := fun i v => ∃ a n, M.Enc h.pairTable a n i ∧ M.PrimTrace h.pairTable f g a n v
  have tot (i) (hi : M.E i M.N) :
      ∃ v, M.E v M.N ∧ p i v ∧ ∀ w, M.E w M.N → p i w → w = v := by
    obtain ⟨a,n,e,u⟩ := h.unpair_total hi
    obtain ⟨ha,hn,_⟩ := (h.pairTable_spec _ _ _).mp e
    obtain ⟨v,hv,tv⟩ := h.prim_total hf.1 hg.1 ha hn
    refine ⟨v,hv,⟨a,n,e,tv⟩,?_⟩
    rintro w _ ⟨b,m,d,tw⟩
    obtain ⟨rfl,rfl⟩ := u _ _ d
    exact h.prim_unique hf.1 hg.1 hn tw tv
  obtain ⟨t,ft,et⟩ := h.function M.N M.N p (by unfold p PrimTrace Enc; zf_form) tot
  have rule (i v) : M.App t i v ↔ p i v := by
    refine ⟨fun a => ((et _ _).mp a).2.2,fun a => (et _ _).mpr ⟨?_,?_,a⟩⟩
    · obtain ⟨_,_,e,_⟩ := a
      exact ((h.pairTable_spec _ _ _).mp e).2.2.1
    · obtain ⟨_,_,_,_,fb,bv,_⟩ := a
      exact (h.app_mem fb bv).2
  refine ⟨t,h.binary_rt hf hg ft (.inr (.inr rule)),?_,?_⟩
  · intro a k v e fv
    exact (rule _ _).mpr ⟨_,_,e,h.prim_zero g hf.1 fv⟩
  · intro a n k v j l w m e tv ej el gw em
    obtain ⟨b,i,d,tr⟩ := (rule _ _).mp tv
    obtain ⟨rfl,rfl⟩ := h.cone_enc_inj d e
    exact (rule _ _).mpr ⟨_,_,em,h.prim_step hg.1 tr ej el gw⟩

end IU872.ZF.Ops.Model
