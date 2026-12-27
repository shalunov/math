import UseRules

/-! Persistence of defined outputs. An internal finite collection of
prefix bounds can be replaced by one bound. The argument applies to
every step of an internal trace and every earlier test of a search. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {G A y t g a f b n i v : V}

def UValue (M : Ops V) (G y n i v : V) :=
  ∀ z r, M.App G z r → M.Same n y z → M.App r i v

def ULocal (M : Ops V) (G y g : V) :=
  ∀ i v, M.App g i v → ∃ n, M.E n M.N ∧ UValue M G y n i v

include h in
private theorem use_bound (hn : M.E n M.N) (p : V → V → Prop)
    (fo : M.FO (fun x : V × V => p x.1 x.2))
    (each : ∀ j, M.E j n → ∃ k, M.E k M.N ∧ p j k) :
    ∃ b, M.E b M.N ∧ ∀ j, M.E j n → ∃ k, M.Sub k b ∧ p j k := by
  obtain ⟨r,_,er⟩ := h.graph M.N M.N p fo
  let P := fun u => M.Sub u n → ∃ b, M.E b M.N ∧ ∀ j, M.E j u → ∃ k, M.Sub k b ∧ M.App r j k
  have base : P M.zero := fun _ => ⟨_,h.ind.1,fun _ e => (h.empty e).elim⟩
  have step (u) (hu : M.E u M.N) (ih : P u) : P (M.succ u) := by
    intro sub
    obtain ⟨a,ha,prior⟩ := ih (fun _ e => sub _ (h.succ.mpr (.inl e)))
    obtain ⟨k,hk,pk⟩ := each _ (sub u h.ord_next)
    obtain ⟨b,hb,ab,kb⟩ := h.take_max ha hk
    refine ⟨b,hb,?_⟩
    intro j hj
    rcases h.succ.mp hj with e|rfl
    · obtain ⟨l,la,rj⟩ := prior j e
      exact ⟨l,fun _ e => ab _ (la _ e),rj⟩
    · exact ⟨k,kb,(er _ _).mpr ⟨hu,hk,pk⟩⟩
  obtain ⟨b,hb,all⟩ := h.nat_ind P (by unfold P Sub; zf_form) base step hn (fun _ e => e)
  refine ⟨b,hb,?_⟩
  intro j hj
  obtain ⟨k,kb,a⟩ := all _ hj
  exact ⟨k,kb,((er _ _).mp a).2.2⟩

private theorem trace_local (rg : ULocal M G y g) (ra : ULocal M A y a) (hn : M.E n M.N)
    (tr : M.PrimTrace h.pairTable g a b n v) :
    ∃ m, M.E m M.N ∧ ∀ z g' a', M.App G z g' → M.App A z a' → M.Same m y z →
      M.PrimTrace h.pairTable g' a' b n v := by
  obtain ⟨u,fu,uv,⟨c,gc,uc⟩,step⟩ := tr
  obtain ⟨k,hk,start⟩ := rg _ _ gc
  let p := fun i m => ∃ s j l w, M.App u i s ∧ M.Enc h.pairTable i s j ∧
    M.Enc h.pairTable b j l ∧ UValue M A y m l w ∧ M.App u (M.succ i) w
  have one (i) (hi : M.E i n) : ∃ m, M.E m M.N ∧ p i m := by
    obtain ⟨s,j,l,w,us,ej,el,aw,uw⟩ := step _ hi
    obtain ⟨m,hm,vw⟩ := ra _ _ aw
    exact ⟨m,hm,s,j,l,w,us,ej,el,vw,uw⟩
  obtain ⟨d,hd,all⟩ := h.use_bound hn p (by unfold p UValue Same Enc; zf_form) one
  obtain ⟨m,hm,km,dm⟩ := h.take_max hk hd
  refine ⟨m,hm,?_⟩
  intro z g' a' zg za yz
  refine ⟨u,fu,uv,⟨c,start _ _ zg (same_cut yz km),uc⟩,?_⟩
  intro i hi
  obtain ⟨e,ed,s,j,l,w,us,ej,el,vw,uw⟩ := all _ hi
  exact ⟨s,j,l,w,us,ej,el,vw _ _ za (same_cut (same_cut yz dm) ed),uw⟩

private theorem search_local (rg : ULocal M G y g) (rule : M.SearchRule h.pairTable g f)
    (fv : M.App f i v) :
    ∃ m, M.E m M.N ∧ ∀ z g' f', M.App G z g' → M.Same m y z →
      M.SearchRule h.pairTable g' f' → M.App f' i v := by
  obtain ⟨⟨k,ek,gk⟩,early⟩ := (rule i v).mp fv
  have hv := ((h.pairTable_spec _ _ _).mp ek).2.1
  obtain ⟨u,hu,hit⟩ := rg _ _ gk
  let p := fun j m => ∃ l w, M.Enc h.pairTable i j l ∧ UValue M G y m l w ∧ ¬ w = M.zero
  have one (j) (hj : M.E j v) : ∃ m, M.E m M.N ∧ p j m := by
    obtain ⟨l,w,el,gw,nz⟩ := early _ hj
    obtain ⟨m,hm,vw⟩ := rg _ _ gw
    exact ⟨m,hm,l,w,el,vw,nz⟩
  obtain ⟨d,hd,all⟩ := h.use_bound hv p (by unfold p UValue Same Enc; zf_form) one
  obtain ⟨m,hm,um,dm⟩ := h.take_max hu hd
  refine ⟨m,hm,?_⟩
  intro z g' f' zg yz rule'
  refine (rule' _ _).mpr ⟨⟨k,ek,hit _ _ zg (same_cut yz um)⟩,?_⟩
  intro j hj
  obtain ⟨e,ed,l,w,el,vw,nz⟩ := all _ hj
  exact ⟨l,w,el,vw _ _ zg (same_cut (same_cut yz dm) ed),nz⟩

theorem use_act_local (rg : ULocal M G y g) (ra : ULocal M A y a)
    (act : h.UAct t g a f) (fv : M.App f i v) :
    ∃ m, M.E m M.N ∧ ∀ z g' a' f', M.App G z g' → M.App A z a' → M.Same m y z →
      h.UAct t g' a' f' → M.App f' i v := by
  rcases act with ⟨rfl,r⟩|⟨rfl,r⟩|⟨rfl,r⟩|⟨rfl,r⟩
  · obtain ⟨j,k,gj,ak,e⟩ := (r _ _).mp fv
    obtain ⟨u,hu,x⟩ := rg _ _ gj
    obtain ⟨w,hw,b⟩ := ra _ _ ak
    obtain ⟨m,hm,um,wm⟩ := h.take_max hu hw
    refine ⟨m,hm,?_⟩
    intro z g' a' f' zg za yz act'
    have p := h.use_labels (p := True) (q := False) (r := False) (s := False)
      (.inl ⟨rfl,trivial⟩) act'
    rcases p with ⟨_,r'⟩|⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩
    · exact (r' _ _).mpr ⟨j,k,x _ _ zg (same_cut yz um),b _ _ za (same_cut yz wm),e⟩
    all_goals exact bad.elim
  · obtain ⟨j,aj,gv⟩ := (r _ _).mp fv
    obtain ⟨u,hu,x⟩ := rg _ _ gv
    obtain ⟨w,hw,b⟩ := ra _ _ aj
    obtain ⟨m,hm,um,wm⟩ := h.take_max hu hw
    refine ⟨m,hm,?_⟩
    intro z g' a' f' zg za yz act'
    have p := h.use_labels (p := False) (q := True) (r := False) (s := False)
      (.inr (.inl ⟨rfl,trivial⟩)) act'
    rcases p with ⟨bad,_⟩|⟨_,r'⟩|⟨bad,_⟩|⟨bad,_⟩
    · exact bad.elim
    · exact (r' _ _).mpr ⟨j,b _ _ za (same_cut yz wm),x _ _ zg (same_cut yz um)⟩
    all_goals exact bad.elim
  · obtain ⟨b,n,e,tr⟩ := (r _ _).mp fv
    obtain ⟨m,hm,keep⟩ := h.trace_local rg ra ((h.pairTable_spec _ _ _).mp e).2.1 tr
    refine ⟨m,hm,?_⟩
    intro z g' a' f' zg za yz act'
    have p := h.use_labels (p := False) (q := False) (r := True) (s := False)
      (.inr (.inr (.inl ⟨rfl,trivial⟩))) act'
    rcases p with ⟨bad,_⟩|⟨bad,_⟩|⟨_,r'⟩|⟨bad,_⟩
    · exact bad.elim
    · exact bad.elim
    · exact (r' _ _).mpr ⟨b,n,e,keep _ _ _ zg za yz⟩
    · exact bad.elim
  · obtain ⟨m,hm,keep⟩ := h.search_local rg r fv
    refine ⟨m,hm,?_⟩
    intro z g' a' f' zg _ yz act'
    have p := h.use_labels (p := False) (q := False) (r := False) (s := True)
      (.inr (.inr (.inr ⟨rfl,trivial⟩))) act'
    rcases p with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,r'⟩
    · exact bad.elim
    · exact bad.elim
    · exact bad.elim
    · exact keep _ _ _ zg yz r'

end IU872.ZF.Ops.Model
