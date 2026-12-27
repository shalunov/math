import UseAvoid

/-! Joining a fixed tape to a variable one preserves agreement on each
initial segment. Read one output value at a time to code the entire success
set of a uniform program by one internal sequence of prefix-open sets. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {v x y x' y' n i j F f b c : V}

include h in
theorem use_twice_bound (tw : M.Twice i j) : M.E i (M.succ j) := by
  obtain ⟨D,_,e⟩ := h.graph M.N M.N (fun a b => M.E a (M.succ b)) (by zf_form)
  have step : M.Steps D := by
    refine ⟨(e _ _).mpr ⟨h.ind.1,h.ind.1,h.ord_next⟩,?_⟩
    intro a b ha hb ab
    have hb' := h.ind.2 _ hb
    have le := h.succ_below hb' ((e _ _).mp ab).2.2
    exact (e _ _).mpr ⟨h.ind.2 _ ha,h.ind.2 _ hb',h.succ.mpr (.inl le)⟩
  exact ((e _ _).mp (tw.2.2 D step)).2.2

include h in
theorem use_same_join (hn : M.E n M.N)
    (j : M.Flattens v x y) (j' : M.Flattens v x' y') (s : M.Same n x x') :
    M.Same n y y' := by
  intro a ha b
  rcases h.twice_cover ((h.nat_props hn).1 _ ha) with ⟨i,t⟩|⟨i,k,t,rfl⟩
  · exact ((j _ _ t).1 b).symm.trans ((j' _ _ t).1 b)
  · have hi := (h.nat_props hn).2 _ ha _ (h.use_twice_bound t)
    exact ((j _ _ t).2 b).symm.trans ((s i hi b).trans ((j' _ _ t).2 b))

theorem use_prefix_same (hx : M.E x h.tape) (hx' : M.E x' h.tape)
    (fc : M.IsFun c n M.two) (cx : M.Sub c x) (cx' : M.Sub c x') : M.Same n x x' := by
  intro i hi b
  obtain ⟨a,_,ia,_⟩ := fc.2 _ hi
  constructor
  · intro ib
    obtain rfl := h.app_unique (h.space_iff.mp hx) (show M.App x i a from cx _ ia) ib
    exact cx' _ ia
  · intro ib
    obtain rfl := h.app_unique (h.space_iff.mp hx') (show M.App x' i a from cx' _ ia) ib
    exact cx _ ia

/-- A defined value persists throughout a cylinder in the variable tape,
even if other inputs of the resulting partial graph are undefined. -/
theorem use_value_open (hv : M.E v h.tape) (u : h.UFamily F)
    (hx : M.E x h.tape) (j : M.Flattens v x y) (yf : M.App F y f) (ib : M.App f i b) :
    ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧ M.Sub c x ∧
      ∀ t, M.E t h.tape → M.Sub c t →
        ∃ z g, M.E z h.tape ∧ M.Flattens v t z ∧ M.App F z g ∧ M.App g i b := by
  obtain ⟨n,hn,keep⟩ := (u.2 _ _ yf).2.2 _ _ ib
  obtain ⟨c,fc,cx⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp hx)
  refine ⟨n,c,hn,fc,cx,?_⟩
  intro t ht ct
  obtain ⟨z,hz,j'⟩ := h.join_tapes hv ht
  obtain ⟨g,_,zg,_⟩ := u.1.2 _ hz
  exact ⟨z,g,hz,j',zg,keep _ _ zg (h.use_same_join hn j j'
    (h.use_prefix_same hx ht fc cx ct))⟩

/-- There is one internal family of opens, indexed by the input positions
of the target tape. Agreement on all positions forces equality even for
a partial output graph, since the target tape itself is total. -/
theorem use_open (hv : M.E v h.tape) (hc : M.E c h.tape) (u : h.UFamily F) :
    ∃ W, M.IsFun W M.N (M.pow h.tape) ∧
      (∀ i U, M.E i M.N → M.App W i U → ∀ t, M.E t U →
        ∃ n a, M.E n M.N ∧ M.IsFun a n M.two ∧ M.Sub a t ∧
          ∀ s, M.E s h.tape → M.Sub a s → M.E s U) ∧
      ∀ x, M.E x h.tape →
        ((∃ y, M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y c) ↔
          ∀ i U, M.E i M.N → M.App W i U → M.E x U) := by
  obtain ⟨G,_,eg⟩ := h.graph h.tape h.tape
    (fun x y => M.Flattens v x y) (FO.flattens .c (.prev .root) .last)
  let p := fun i t => ∃ y f b, M.App G t y ∧ M.App F y f ∧ M.App c i b ∧ M.App f i b
  let r := fun i U => ∀ t, M.E t U ↔ M.E t h.tape ∧ p i t
  have tot (i) (_ : M.E i M.N) : ∃ U, M.E U (M.pow h.tape) ∧ r i U ∧
      ∀ W, M.E W (M.pow h.tape) → r i W → W = U := by
    obtain ⟨U,e⟩ := h.sep h.tape (p i) (by unfold p; zf_form)
    exact ⟨U,h.pow.mpr (fun _ ht => ((e _).mp ht).1),e,
      fun _ _ w => h.ext (fun t => (w t).trans (e t).symm)⟩
  obtain ⟨W,fw,ew⟩ := h.function M.N (M.pow h.tape) r (by unfold r p; zf_form) tot
  have read {i U} (a : M.App W i U) : r i U := ((ew _ _).mp a).2.2
  refine ⟨W,fw,?_,?_⟩
  · intro i U _ a t ht
    obtain ⟨rt,y,f,b,ty,yf,cb,fb⟩ := (read a _).mp ht
    obtain ⟨n,d,hn,fd,dt,openAt⟩ := h.use_value_open hv u rt ((eg _ _).mp ty).2.2 yf fb
    refine ⟨n,d,hn,fd,dt,?_⟩
    intro s hs ds
    obtain ⟨z,g,hz,join,zg,gb⟩ := openAt _ hs ds
    exact (read a _).mpr ⟨hs,z,g,b,(eg _ _).mpr ⟨hs,hz,join⟩,zg,cb,gb⟩
  intro x hx
  constructor
  · rintro ⟨y,hy,j,yc⟩ i U hi a
    obtain ⟨b,_,cb,_⟩ := (h.space_iff.mp hc).2 _ hi
    exact (read a _).mpr ⟨hx,y,c,b,(eg _ _).mpr ⟨hx,hy,j⟩,yc,cb,cb⟩
  intro all
  obtain ⟨y,hy,j⟩ := h.join_tapes hv hx
  obtain ⟨f,_,yf,_⟩ := u.1.2 _ hy
  have pf := (u.2 _ _ yf).1
  have pc := h.partial_tape hc
  have eq : f = c := by
    apply h.use_ext pf pc
    intro i b hi
    obtain ⟨U,_,a,_⟩ := fw.2 _ hi
    obtain ⟨_,z,g,d,xz,zg,cd,gd⟩ := (read a _).mp (all _ _ hi a)
    obtain ⟨_,hz,j'⟩ := (eg _ _).mp xz
    obtain rfl := h.flat_unique (h.tape_sub _ hy) (h.tape_sub _ hz) j j'
    obtain rfl := h.app_unique u.1 yf zg
    exact ⟨fun fb => (pf.2 _ _ _ gd fb) ▸ cd,fun cb => (pc.2 _ _ _ cd cb) ▸ gd⟩
  exact ⟨y,hy,j,eq ▸ yf⟩

end IU872.ZF.Ops.Model
