import B2SubtreeCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


theorem subtreeCopy.nonempty (c : subtreeCopy V L I J U F P A T f π R)
    (u : ∃ x, V.mem x (V.app L V.empty)) (nw : V.mem n V.omega) :
    ∃ x, V.mem x (V.app (V.app f L) n) := by
  have h := c.placed
  have t := h.tree
  have z := V.laws.infinity.1.1
  obtain ⟨g,q⟩ := t.diagram.arrow _ _ z nw (t.root _ nw)
  obtain ⟨x,m⟩ := u
  have r := (t.diagram.admissible _ _ _ z nw (t.root _ nw) q).1
  have s := h.nodes nw
  rw [h.read nw]
  have a := (r.2 _ m).1
  by_contra v
  have zero := h.hull.nats _ z
  have eq : V.app f (V.app L n) = V.empty := V.laws.ext _ _ (fun b =>
    ⟨fun w => (v ⟨_,w⟩).elim,fun w => (V.laws.empty_spec b w).elim⟩)
  have j := h.hull.c.injective _ _ s zero (eq.trans (h.hull.c.digit z).symm)
  rw [j] at a
  exact V.laws.empty_spec _ a

theorem subtreeCopy.enumerations (c : subtreeCopy V L I J U F P A T f π R)
    (u : ∃ x, V.mem x (V.app L V.empty)) :
    ∃ E, chartEnum V (V.app f L) T E := by
  have v := c.placed.hull.c
  have b i (w : V.mem i V.omega) : V.sub (V.app (V.app f L) i) T := by
    rw [c.placed.read w]
    exact v.transitive _ (v.maps.1.2 _ (c.placed.nodes w)).1
  obtain ⟨W,w⟩ := V.map_space V.omega T
  obtain ⟨D,d⟩ := V.relate V.omega W (push (V.app f L) (V.env V.omega))
    (fun s => ∃ X, V.atPair (s 2) (s 0) X ∧ V.Map (s 1) (s 3) X ∧
      ∀ x, V.mem x X → ∃ k, V.atPair (s 1) k x) (by sets16410)
  change V.Rel V.omega W D (fun i e => ∃ X, V.atPair (V.app f L) i X ∧ V.Map e V.omega X ∧
      ∀ x, V.mem x X → ∃ k, V.atPair e k x) at d
  have l := (c.placed.hull.naturals c.placed.stages c.placed.values c.placed.tree.levels).1
  obtain ⟨E,m,y⟩ := select d (by
    intro i z
    obtain ⟨e,h,o⟩ := V.onto_of_small (c.elementary z).1 (c.nonempty u z)
    refine ⟨e,(w _).mpr ⟨h.1,fun _ a => ⟨b _ z _ (h.2 _ a).1,(h.2 _ a).2⟩⟩,
      _,(l.2 _ z).2,h,?_⟩
    intro x r
    obtain ⟨k,t,rfl⟩ := o _ r
    exact ⟨_,(h.2 _ t).2⟩)
  refine ⟨E,⟨_,m⟩,?_⟩
  intro i z
  obtain ⟨X,r,h,t⟩ := y i z
  rw [← map_at l r] at h t
  refine ⟨b _ z,h,?_⟩
  intro x r₁
  obtain ⟨k,g⟩ := t x r₁
  exact ⟨_,(pair_domain h g).1,map_at h g⟩

theorem subtreeCopy.rootMap (c : subtreeCopy V L I J U F P A T f π R) :
    Elementary V (V.app (V.app f L) V.empty) (V.app L V.empty) π := by
  rw [← c.run.start]
  exact (c.elementary V.laws.infinity.1.1).2

theorem subtreeCopy.attempts (c : subtreeCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) :
    ∃ D Z, (∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty (V.app f I) E
      (V.app f J) π (V.app L V.empty) x) ∧
      (∀ x y, V.atPair Z x y ↔ V.mem x D ∧ V.mem y D ∧ ActualAttemptExtends V x y) ∧
      (OriginalGoodAttemptLimit V (V.app f L) (V.app f I) π (V.app L V.empty) ∨
        ∃ θ r, V.Ordinal θ ∧ V.Map r D θ ∧
          ∀ x y, V.mem x D → V.mem y D → V.atPair Z x y → V.mem (V.app r x) (V.app r y)) :=
  actual_attempt_tree_dichotomy c.placed.diag
    (c.placed.hull.forward c.placed.order c.placed.tree.forward)
    (c.placed.hull.naturals c.placed.stages c.placed.values c.placed.tree.levels).1
    e.total e.unique e.index (fun i z => (e.2 i z).1)

theorem subtree.singleton (d : subtree V L I J U F) :
    ∃ n p, chartPath V V.omega V.empty I V.empty n p := by
  have m : V.Map V.empty V.empty V.omega := ⟨fun _ l => (V.laws.empty_spec _ l).elim,
    fun _ l => (V.laws.empty_spec _ l).elim⟩
  have z := V.laws.infinity.1.1
  obtain ⟨p,b,r⟩ := chartAppend m z
  have e := (r _ _).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨_,p,V.laws.infinity.1.2 _ z,(V.mem_succ _ _).mpr (.inr rfl),b,e,?_,?_⟩
  · intro i j x y ij _ b'
    have t := ((r _ _).mp b').resolve_left (V.laws.empty_spec _)
    exact (V.laws.empty_spec _ (t.1 ▸ ij)).elim
  intro i
  constructor
  · rintro (rfl|l)
    · exact ⟨_,e⟩
    exact (V.laws.empty_spec _ (d.forward _ _ l)).elim
  rintro ⟨k,l⟩
  exact .inl (((r _ _).mp l).resolve_left (V.laws.empty_spec _)).2

theorem subtree.append (d : subtree V L I J U F)
    (z : V.mem n V.omega) (v : chartPred V I k n)
    (a : chartPath V V.omega V.empty I k m p) :
    ∃ l q, chartPath V V.omega V.empty I (V.succ n) l q := by
  obtain ⟨mw,zero,h,r,step,last⟩ := a
  obtain ⟨q,b,e⟩ := chartAppend h (V.laws.infinity.1.2 _ z)
  have hit x (u : TreeStep V I x k) : V.atPair I x (V.succ n) := by
    rcases u with rfl|l
    · exact v.1
    exact d.trans _ _ _ l v.1
  refine ⟨_,q,V.laws.infinity.1.2 _ mw,(V.mem_succ _ _).mpr (.inl zero),b,
    (e _ _).mpr (.inl r),?_,?_⟩
  · intro i j x y l a₁ a₂
    rcases (e _ _).mp a₂ with c|⟨rfl,rfl⟩
    · have jm := (pair_domain h c).1
      rcases (e _ _).mp a₁ with t|⟨rfl,_⟩
      · exact step i j x y l t c
      exact (IU16410.not_self V _ ((ord_mem V.omega_ord mw).1 _ jm _ l)).elim
    rcases (e _ _).mp a₁ with t|⟨rfl,_⟩
    · exact hit _ ((last _).mpr ⟨_,t⟩)
    exact (IU16410.not_self V _ l).elim
  intro i
  constructor
  · rintro (rfl|a)
    · exact ⟨_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    obtain ⟨j,t⟩ := (last _).mp (v.2 _ a)
    exact ⟨_,(e _ _).mpr (.inl t)⟩
  rintro ⟨j,t⟩
  rcases (e _ _).mp t with c|w
  · exact .inr (hit _ ((last _).mpr ⟨_,c⟩))
  exact .inl w.2

theorem subtree.ancestors (d : subtree V L I J U F) (i : V.obj)
    (iw : V.mem i V.omega) : ∃ n p, chartPath V V.omega V.empty I i n p := by
  have u : ∀ m, V.mem m V.omega → ∀ k, (V.mem k m ∨ k = m) →
      ∃ n p, chartPath V V.omega V.empty I k n p := by
    refine V.induct (push V.omega (push V.empty (V.env I)))
      (fun s => ∀ k, (V.mem k (s 0) ∨ k = s 0) →
        ∃ n p, chartPath V (s 1) (s 2) (s 3) k n p)
      (by unfold chartPath TreeStep; sets16410) ?_ ?_
    · intro k r
      change V.mem k V.empty ∨ k = V.empty at r
      rw [r.resolve_left (V.laws.empty_spec _)]
      exact d.singleton
    intro n nw ih k l
    change V.mem k (V.succ n) ∨ k = V.succ n at l
    rcases l with a|rfl
    · exact ih k ((V.mem_succ _ _).mp a)
    obtain ⟨j,p⟩ := d.pred n nw
    obtain ⟨m,q,t⟩ := ih j (p.early d.forward nw).2
    exact d.append nw p t
  exact u _ iw _ (.inr rfl)

theorem chartPath.subEarlier (a : chartPath V V.omega V.empty I k n p)
    (d : subtree V L I J U F) (u : V.atPair p i x) (v : V.atPair p j y)
    (xy : V.atPair I x y) : V.mem i j := by
  have g := a.2.2.1
  have s := (ord_mem V.omega_ord a.1).2.2 i j (pair_domain g u).1 (pair_domain g v).1
  rcases s with rfl|e|e
  · have eq := (map_at g u).symm.trans (map_at g v)
    subst y
    exact (IU16410.not_self V _ (d.forward _ _ xy)).elim
  · exact e
  have b := a.2.2.2.2.1 _ _ _ _ e v u
  exact (IU16410.not_self V _ (d.forward _ _ (d.trans _ _ _ xy b))).elim

theorem chartPath.subBefore (a : chartPath V V.omega V.empty I k n p)
    (d : subtree V L I J U F) (u : V.atPair p i x) (y : V.obj) (yx : V.atPair I y x) :
    ∃ j, V.mem j i ∧ V.atPair p j y := by
  have last := a.2.2.2.2.2
  have t : TreeStep V I y k := by
    rcases (last _).mpr ⟨_,u⟩ with rfl|t
    · exact .inr yx
    exact .inr (d.trans _ _ _ yx t)
  obtain ⟨j,r⟩ := (last _).mp t
  exact ⟨j,a.subEarlier d r u yx,r⟩

theorem chartPath.subLocation (a : chartPath V V.omega V.empty I k n p)
    (b : chartPath V V.omega V.empty I ℓ m q)
    (d : subtree V L I J U F) (u : V.atPair p i x) (v : V.atPair q j x) : i = j := by
  obtain ⟨D,t⟩ := V.cut V.omega (push p (V.env q)) (fun s =>
    ∃ i j, V.atPair (s 1) i (s 0) ∧ V.atPair (s 2) j (s 0) ∧ i ≠ j) (by sets16410)
  change ∀ y, V.mem y D ↔ V.mem y V.omega ∧
    ∃ i j, V.atPair p i y ∧ V.atPair q j y ∧ i ≠ j at t
  by_contra l
  have xd := (t _).mpr ⟨(pair_domain a.2.2.1 u).2,_,_,u,v,l⟩
  obtain ⟨y,yd,z⟩ := V.laws.foundation D (by
    intro e
    exact V.laws.empty_spec _ (e ▸ xd))
  obtain ⟨yw,i',j',s,r,ne⟩ := (t _).mp yd
  apply ne
  apply V.laws.ext
  intro h
  constructor
  · intro hi
    have c := a.2.2.1.2 _ ((ord_mem V.omega_ord a.1).1 _ (pair_domain a.2.2.1 s).1 _ hi)
    have e := a.2.2.2.2.1 _ _ _ _ hi c.2 s
    obtain ⟨l',lt,g⟩ := b.subBefore d r _ e
    have eq : h = l' := by
      by_contra δ
      exact z _ (d.forward _ _ e) ((t _).mpr ⟨c.1,_,_,c.2,g,δ⟩)
    exact eq.symm ▸ lt
  intro hj
  have c := b.2.2.1.2 _ ((ord_mem V.omega_ord b.1).1 _ (pair_domain b.2.2.1 r).1 _ hj)
  have e := b.2.2.2.2.1 _ _ _ _ hj c.2 r
  obtain ⟨l',lt,g⟩ := a.subBefore d s _ e
  have eq : l' = h := by
    by_contra δ
    exact z _ (d.forward _ _ e) ((t _).mpr ⟨c.1,_,_,g,c.2,δ⟩)
  exact eq ▸ lt

theorem chartPath.subPrefix (a : chartPath V V.omega V.empty I k n p)
    (b : chartPath V V.omega V.empty I ℓ m q)
    (d : subtree V L I J U F) (e : V.atPair I k ℓ) : V.mem n m ∧ V.sub p q := by
  obtain ⟨j,w⟩ := (b.2.2.2.2.2 _).mp (.inl rfl)
  have u i x (t : V.atPair p i x) : V.mem i j ∧ V.atPair q i x := by
    have r : V.atPair I x ℓ := by
      rcases (a.2.2.2.2.2 _).mpr ⟨_,t⟩ with rfl|c
      · exact e
      exact d.trans _ _ _ c e
    obtain ⟨l,h,g⟩ := b.subBefore d w _ r
    exact (a.subLocation b d t g).symm ▸ And.intro h g
  have nj : V.sub n j := fun _ z => (u _ _ (a.2.2.1.2 _ z).2).1
  have jm := (pair_domain b.2.2.1 w).1
  have jw := V.omega_ord.1 _ b.1 _ jm
  constructor
  · rcases V.omega_ord.2.2 _ _ a.1 jw with rfl|l|l
    · exact jm
    · exact (ord_mem V.omega_ord b.1).1 _ jm _ l
    exact (IU16410.not_self V _ (nj _ l)).elim
  intro t z
  obtain ⟨i,r,rfl⟩ := a.2.2.1.1 _ z
  exact (u _ _ (a.2.2.1.2 _ r).2).2

theorem chartPath.subCollapse (a : chartPath V V.omega V.empty I k n p)
    (c : subtreePlaced V L I J U F P A T f) (kw : V.mem k V.omega) :
    chartPath V V.omega V.empty (V.app f I) k n p := by
  have u := c.hull
  obtain ⟨w,z,m,b,s,r⟩ := a
  refine ⟨w,z,m,b,fun i j x y ij ix jy => (u.order c.order (pair_domain m ix).2
    (pair_domain m jy).2).mpr (s _ _ _ _ ij ix jy),?_⟩
  intro i
  rw [← r]
  constructor
  · rintro (h|h)
    · exact .inl h
    have iw := V.omega_ord.1 _ kw _ (u.forward c.order c.tree.forward _ _ h)
    exact .inr ((u.order c.order iw kw).mp h)
  rintro (h|h)
  · exact .inl h
  have iw := V.omega_ord.1 _ kw _ (c.tree.forward _ _ h)
  exact .inr ((u.order c.order iw kw).mpr h)


end IU13B2.Dyadic.InternalTree.Loom
