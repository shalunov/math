import Bundle16410
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {k δ c θ f : M.obj}

theorem bounded_prefix (h : M.Cofinality c k) (hc : M.InfiniteCard c)
    (hk : M.InfiniteCard k) (m : M.Map f c k) {l} (u : M.mem l c) :
    ∃ b, M.mem b k ∧ ∀ i, M.mem i (M.succ l) → M.sub (M.succ (M.ev f i)) b := by
  obtain ⟨j,v,d⟩ := room hc u
  have sub := h.1.1.1 _ v
  obtain ⟨g,b,e⟩ := M.func j k (M.ev f) (by ev16410)
    (fun _ p => ev_mem m (sub _ p))
  apply Classical.byContradiction
  intro n
  apply h.2.2 j v
  refine ⟨g,b,fun x mx => ?_⟩
  apply Classical.byContradiction
  intro no
  apply n
  refine ⟨x,mx,fun i mi => ?_⟩
  have w := d _ mi
  have val := (e _ w).symm.trans (ev_map b w)
  rw [val]
  have p : M.mem (M.app g i) x := by
    rcases hk.1.1.2.2 _ _ mx (b.2 _ w).1 with q|q|q
    · exact (no ⟨_,w,.inl q⟩).elim
    · exact (no ⟨_,w,.inr q⟩).elim
    · exact q
  exact fun z t => ((M.mem_succ _ z).mp t).elim
    (fun a => hk.1.1.2.1 _ mx _ p _ a) (fun a => a.symm ▸ p)

def Decode (M : ZFCModel.{u}) (δ R g x y S : M.obj) :=
  ∀ i, M.mem i δ → (M.mem i S ↔ M.atPair R (M.ev (M.ev g x) i) y)

theorem missing_bit (hk : M.InfiniteCard k) (hw : M.mem M.omega k)
    (p : M.Equinum (M.power δ) k) (R g : M.obj) {b} (v : M.mem b k) :
    ∃ S, M.mem S (M.power δ) ∧ ∀ x y, M.mem x b → M.mem y b → ¬M.Decode δ R g x y S := by
  obtain ⟨a,ha,ua,small⟩ := small_index hk.1 hw v
  obtain ⟨Z,z⟩ := M.cartesian b b
  obtain ⟨C,q⟩ := M.cartesian a a
  obtain ⟨r,e⟩ := M.defineRel (M.power δ) Z (fun s o =>
    ∃ x y, o=M.ordered x y ∧ M.Decode δ R g x y s) (by unfold Decode; ev16410)
  apply Classical.byContradiction
  intro no
  refine smaller hk.1 ua (trans (sym_bound p)
    (trans (disjoint_codes e ?_ ?_) (trans (product_bound z q small small) (square ha q))))
  · intro s u
    apply Classical.byContradiction
    intro n
    exact no ⟨s,u,fun x y w v t => n ⟨_,(z _).mpr ⟨x,y,w,v,rfl⟩,x,y,rfl,t⟩⟩
  · rintro s t _ ms mt _ ⟨x,y,rfl,r1⟩ ⟨u,v,d,r2⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) d
    apply M.laws.ext
    intro i
    have agree (hi : M.mem i δ) := (r1 _ hi).trans (r2 _ hi).symm
    exact ⟨fun e => (agree ((M.laws.power_spec _ _).mp ms _ e)).mp e,
      fun e => (agree ((M.laws.power_spec _ _).mp mt _ e)).mpr e⟩

theorem missing_colors (hc : M.InfiniteCard c) (hk : M.InfiniteCard k)
    (cf : M.Cofinality c k) (lt : M.mem c k)
    (p : M.Equinum (M.power δ) k) (R g : M.obj) (m : M.Map f c k) :
    ∃ d, M.Map d c (M.power δ) ∧
      ∀ l i x y, M.mem l c → M.mem i (M.succ l) → M.mem x (M.succ (M.ev f i)) →
        M.mem y (M.succ (M.ev f i)) → ¬M.Decode δ R g x y (M.ev d l) := by
  have hw : M.mem M.omega k :=
    hc.2.elim (fun e => e ▸ lt) fun w => hk.1.1.1 _ lt _ w
  obtain ⟨r,e⟩ := M.defineRel c (M.power δ) (fun l S =>
    ∀ i x y, M.mem i (M.succ l) → M.mem x (M.succ (M.ev f i)) →
        M.mem y (M.succ (M.ev f i)) → ¬M.Decode δ R g x y S) (by unfold Decode; ev16410)
  obtain ⟨d,h,a⟩ := select e fun l u => by
    obtain ⟨b,v,s⟩ := bounded_prefix cf hc hk m u
    obtain ⟨S,w,t⟩ := missing_bit hk hw p R g v
    exact ⟨S,w,fun i x y j r q => t x y (s _ j _ r) (s _ j _ q)⟩
  refine ⟨_,h,fun l i x y u => ?_⟩
  rw [ev_map h u]
  exact a _ u i x y

theorem injections (h : M.Next c θ) :
    ∃ j A, M.Map j θ A ∧ ∀ y, M.mem y θ → M.Map (M.ev j y) y c ∧ M.InjOn (M.ev j y) y := by
  obtain ⟨C,z⟩ := M.cartesian θ c
  obtain ⟨r,e⟩ := M.defineRel θ (M.power C) (fun y f => M.Map f y c ∧
    ∀ u v, M.mem u y → M.mem v y → M.ev f u = M.ev f v → u=v) (by ev16410)
  obtain ⟨j,m,t⟩ := select e fun y u => by
    obtain ⟨f,b,i⟩ := next_low h u
    refine ⟨f,(M.laws.power_spec _ _).mpr ?_,b,fun _ _ a d => ev_inj b i a d⟩
    intro w v
    obtain ⟨x,a,rfl⟩ := b.1 _ v
    exact (z _).mpr ⟨_,_,h.1.1.1 _ u _ a,(b.2 _ a).1,rfl⟩
  refine ⟨j,_,m,fun y u => ?_⟩
  rw [ev_map m u]
  obtain ⟨b,i⟩ := t _ u
  exact ⟨b,fun x v a d p => i _ _ a d (by rw [ev_map b a,ev_map b d,p])⟩

end IU16410.ZFCModel
