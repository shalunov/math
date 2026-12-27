import MissingColor16410
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {k δ c θ f j : M.obj}

theorem square_obstruction (hc : M.InfiniteCard c) (hk : M.InfiniteCard k)
    (_cf : M.Cofinality c k) (next : M.Next c θ)
    (m : M.Map f c k) (cover : ∀ x, M.mem x k → ∃ i, M.mem i c ∧
      (x=M.app f i ∨ M.mem x (M.app f i)))
    (inj : ∀ y, M.mem y θ → M.Map (M.ev j y) y c ∧ M.InjOn (M.ev j y) y)
    {u v} (a : M.Map u θ k) (b : M.Map v θ k)
    (avoid : ∀ i x y, M.mem i c → M.mem x θ → M.mem y θ → M.mem x y →
      M.mem (M.ev u x) (M.succ (M.ev f i)) → M.mem (M.ev v y) (M.succ (M.ev f i)) →
      M.mem (M.ev (M.ev j y) x) i) : False := by
  obtain ⟨r,e⟩ := M.defineRel c θ (fun i x =>
    M.mem (M.ev u x) (M.succ (M.ev f i)) ∧ M.mem (M.ev v x) (M.succ (M.ev f i)))
    (by ev16410)
  apply smaller next.1 next.2.1
  apply cover_bound (r := r) hc (M.refl_bound c)
  · intro x hx
    have p := ev_mem a hx
    have q := ev_mem b hx
    have both : ∃ z, M.mem z k ∧ M.mem (M.ev u x) (M.succ z) ∧ M.mem (M.ev v x) (M.succ z) := by
      rcases hk.1.1.2.2 _ _ p q with w|w|w
      · exact ⟨_,q,(M.mem_succ _ _).mpr (.inr w),(M.mem_succ _ _).mpr (.inr rfl)⟩
      · exact ⟨_,q,(M.mem_succ _ _).mpr (.inl w),(M.mem_succ _ _).mpr (.inr rfl)⟩
      · exact ⟨_,p,(M.mem_succ _ _).mpr (.inr rfl),(M.mem_succ _ _).mpr (.inl w)⟩
    obtain ⟨z,l,s,t⟩ := both
    obtain ⟨i,hi,g⟩ := cover z l
    refine ⟨i,hi,(e.2 _ _ hi hx).mpr ?_⟩
    dsimp only
    rw [ev_map m hi]
    rcases g with rfl|g
    · exact ⟨s,t⟩
    have d : M.sub (M.succ z) (M.succ (M.app f i)) := fun y hy => (M.mem_succ _ _).mpr
      (.inl (((M.mem_succ _ _).mp hy).elim
        (fun z => hk.1.1.2.1 _ (m.2 _ hi).1 _ g _ z) (fun z => z.symm ▸ g)))
    exact ⟨d _ s,d _ t⟩
  intro i hi B h
  have low (x) (p : M.mem x B) := ((h _).mp p).1
  have hit (x) (p : M.mem x B) := (e.2 _ _ hi (low _ p)).mp ((h _).mp p).2
  obtain ⟨w,d⟩ := M.defineRel B B (fun x y => M.mem x y) (by ev16410)
  have order : M.WellOrder B w := by
    refine ⟨fun x y p q => ?_,fun x p t => not_self M x ((d.2 _ _ p p).mp t),?_⟩
    · rcases next.1.1.2.2 _ _ (low _ p) (low _ q) with v|v|v
      · exact .inl v
      · exact .inr (.inl ((d.2 _ _ p q).mpr v))
      · exact .inr (.inr ((d.2 _ _ q p).mpr v))
    · rintro D s ⟨y,q⟩
      obtain ⟨x,p,t⟩ := M.laws.foundation D (nonempty_set q)
      exact ⟨x,p,fun z u l => t _ ((d.2 _ _ (s _ u) (s _ p)).mp l) u⟩
  apply wellOrder_bound order hc.1.1
  intro y p D s before big
  obtain ⟨g,n⟩ := inj _ (low _ p)
  have us (x) (z : M.mem x D) := (d.2 _ _ (s _ z) p).mp (before _ z)
  obtain ⟨l,o⟩ := M.func D i (M.ev (M.ev j y)) (by ev16410)
    (fun x z => avoid _ _ _ hi (low _ (s _ z)) (low _ p) (us _ z)
      (hit _ (s _ z)).1 (hit _ p).2)
  obtain ⟨hl,l'⟩ := o
  apply smaller hc.1 hi
  refine trans big ⟨l,hl,fun x z t w a => ev_inj g n (us _ t) (us _ w) ?_⟩
  rw [←l' _ t,←l' _ w,ev_map hl t,ev_map hl w,a]

theorem bundle_rows (hδ : M.InfiniteCard δ) (hk : M.InfiniteCard k)
    (p : M.Equinum (M.power δ) k) :
    ∃ g S, M.Map g k S ∧ (∀ f, M.mem f S ↔ M.Map f δ k) ∧
      ∀ D θ u, M.Product δ θ D → M.Map u D k →
        ∃ a, M.Map a θ k ∧ ∀ x i, M.mem x θ → M.mem i δ →
          M.ev (M.ev g (M.ev a x)) i = M.ev u (M.ordered i x) := by
  obtain ⟨S,s⟩ := M.map_space δ k
  obtain ⟨f,hf,_⟩ := M.func δ k (fun _ => M.empty) (by ev16410)
    (fun _ _ => inf_sub hk _ M.laws.infinity.1.1)
  obtain ⟨g,h,o⟩ := onto_of_small (pack hδ p (M.refl_bound δ)
    (F := S) (fun _ l => (s _).mp l)) ⟨f,(s _).mpr hf⟩
  refine ⟨g,S,h,s,?_⟩
  intro D θ u d z
  obtain ⟨r,e⟩ := M.defineRel θ k (fun x t => ∀ i, M.mem i δ →
    M.ev (M.ev g t) i = M.ev u (M.ordered i x)) (by ev16410)
  obtain ⟨a,m,b⟩ := select e fun x w => by
    obtain ⟨f,hf,t⟩ := M.func δ k (fun i => M.ev u (M.ordered i x)) (by ev16410)
      (fun i v => ev_mem z ((d _).mpr ⟨_,_,v,w,rfl⟩))
    obtain ⟨l,v,y⟩ := o f ((s _).mpr hf)
    exact ⟨_,v,fun i q => by rw [ev_map h v,y]; exact t i q⟩
  exact ⟨a,m,fun x i v q => by rw [ev_map m v]; exact b x v i q⟩

theorem binary_obstruction (hδ : M.InfiniteCard δ) (hk : M.InfiniteCard k)
    (p : M.Equinum (M.power δ) k) (cf : M.Cofinality c k) (lt : M.mem c k)
    (next : M.Next c θ) (R : M.obj) {D} (d : M.Product δ θ D) :
    ∃ A, M.Rel D θ A (M.atPair A) ∧
    ∀ u v, M.Map u D k → M.Map v θ k →
      (∀ x y, M.mem x D → M.mem y θ →
        (M.atPair A x y ↔ M.atPair R (M.ev u x) (M.ev v y))) → False := by
  obtain ⟨f,m,w⟩ := cf.2.1
  obtain ⟨g,_,_,_,b⟩ := bundle_rows hδ hk p
  have hc := cof_inf hδ hk p cf
  obtain ⟨s,_,miss⟩ := missing_colors hc hk cf lt p R g m
  obtain ⟨j,_,_,inj⟩ := injections next
  obtain ⟨A,e⟩ := M.defineRel D θ (fun z y =>
    ∃ i x, z = M.ordered i x ∧ M.mem i (M.ev s (M.ev (M.ev j y) x))) (by ev16410)
  refine ⟨A,⟨e.1,fun _ _ _ _ => Iff.rfl⟩,?_⟩
  intro u v l t agree
  obtain ⟨a,o,h⟩ := b D θ u d l
  apply square_obstruction hc hk cf next m w inj o t
  intro i x y hi hx hy q z r
  have low := ev_mem (inj _ hy).1 q
  apply Classical.byContradiction
  intro neg
  have sub : M.mem i (M.succ (M.ev (M.ev j y) x)) := by
    apply (M.mem_succ _ _).mpr
    rcases hc.1.1.2.2 _ _ low hi with p|p|p
    · exact .inr p.symm
    · exact (neg p).elim
    · exact .inl p
  apply miss _ _ _ _ low sub z r
  intro n hn
  rw [h _ _ hx hn]
  have p' := (d _).mpr ⟨n,x,hn,hx,rfl⟩
  apply Iff.trans _ (agree _ _ p' hy)
  apply Iff.trans _ (e.2 _ _ p' hy).symm
  exact ⟨fun v => ⟨n,x,rfl,v⟩,fun ⟨l,q,b,t⟩ => by
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) b; exact t⟩

end IU16410.ZFCModel
