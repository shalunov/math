import B2SubtreeRoster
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


theorem chartHistory.subAgrees (h : chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π n D)
    (c : subtreeCopy V L I J U F P A T f π R) :
    ∀ k, V.mem k (V.succ n) → V.app D k = V.app R k := by
  obtain ⟨B,b⟩ := h.domain
  obtain ⟨Y,y⟩ := c.run.domain
  obtain ⟨S,s⟩ := V.cut (V.succ n) (push D (V.env R))
    (fun v => ∃ a b, V.atPair (v 1) (v 0) a ∧ V.atPair (v 2) (v 0) b ∧ a ≠ b) (by sets16410)
  change ∀ k, V.mem k S ↔ V.mem k (V.succ n) ∧
    ∃ a b, V.atPair D k a ∧ V.atPair R k b ∧ a ≠ b at s
  have t := ord_mem V.omega_ord (V.laws.infinity.1.2 _ h.length)
  have w : V.sub (V.succ n) V.omega := V.omega_ord.1 _ (V.laws.infinity.1.2 _ h.length)
  intro k v
  by_contra no
  have bad := (s _).mpr ⟨v,_,_,(b.2 _ v).2,(y.2 _ (w _ v)).2,no⟩
  obtain ⟨i,l,r⟩ := V.laws.foundation S (fun z => V.laws.empty_spec _ (z ▸ bad))
  obtain ⟨m,a,d,q,g,u⟩ := (s _).mp l
  have good p (pi : V.mem p i) : V.app D p = V.app R p := by
    have pn := t.1 _ m _ pi
    by_contra z
    exact r _ pi ((s _).mpr ⟨pn,_,_,(b.2 _ pn).2,(y.2 _ (w _ pn)).2,z⟩)
  apply u
  rw [← map_at b q,← map_at y g]
  rcases V.pred _ (w _ m) with rfl|⟨j,jw,rfl⟩
  · exact h.root.trans c.run.start.symm
  obtain ⟨p,i₀,j₀,pr,l₁,r₁⟩ := c.placed.steps j jw
  have z := h.steps _ _ _ _ jw m pr l₁ r₁
  rw [good _ (c.placed.hull.forward c.placed.order c.placed.tree.forward _ _ pr.1),
    good _ ((V.mem_succ j j).mpr (.inr rfl))] at z
  exact z.unique (c.run.next _ _ _ _ jw pr l₁ r₁) (h.maps _ m) (c.run.maps _ (w _ m))

theorem subtreeCopy.prefix (c : subtreeCopy V L I J U F P A T f π R)
    (nw : V.mem n V.omega) :
    ∃ D, chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π n D := by
  have w : V.sub (V.succ n) V.omega := V.omega_ord.1 _ (V.laws.infinity.1.2 _ nw)
  obtain ⟨D,m,t⟩ := chartRestrict c.run.domain.choose_spec w (fun _ p => p)
  have z : V.mem V.empty (V.succ n) := by
    rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 nw with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    exact (V.laws.empty_spec _ e).elim
  refine ⟨D,nw,⟨_,m⟩,?_,(t _ z).trans c.run.start,?_⟩
  · intro i u
    rw [t _ u]
    exact c.run.maps _ (w _ u)
  intro m' k i j mw l p a b
  have sub := (ord_mem V.omega_ord (V.laws.infinity.1.2 _ nw)).1 _ l
  rw [t _ (sub _ (c.placed.hull.forward c.placed.order c.placed.tree.forward _ _ p.1)),
    t _ (sub _ ((V.mem_succ _ _).mpr (.inr rfl))),t _ l]
  exact c.run.next _ _ _ _ mw p a b

theorem chartHistory.subExtend (h : chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π n D)
    (c : subtreeCopy V L I J U F P A T f π R)
    (p : chartPred V (V.app f I) k n)
    (a : StageArrow V (V.app f J) k (V.succ n) i) (b : StageArrow V J k (V.succ n) j) :
    ∃ τ, Elementary V (V.app (V.app f L) (V.succ n)) (V.app L (V.succ n)) τ ∧
      chartComputation V (V.app (V.app f L) n) i j (V.app D k) (V.app D n) τ ∧
      chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π (V.succ n)
        (V.adjoin D (V.ordered (V.succ n) τ)) := by
  have w := V.laws.infinity.1.2 _ h.length
  have l := (V.mem_succ (V.succ n) (V.succ n)).mpr (.inr rfl)
  have z := h.subAgrees c
  have e := c.run.next _ _ _ _ h.length p a b
  rw [← z _ (c.placed.hull.forward c.placed.order c.placed.tree.forward _ _ p.1),
    ← z _ ((V.mem_succ n n).mpr (.inr rfl))] at e
  refine ⟨_,(c.elementary w).2,e,?_⟩
  obtain ⟨G,u⟩ := c.prefix w
  have m := u.domain.choose_spec
  have d := h.domain.choose_spec
  have eq : G = V.adjoin D (V.ordered (V.succ n) (V.app R (V.succ n))) := by
    apply V.laws.ext
    intro x
    rw [V.adjoin_iff]
    constructor
    · intro t
      obtain ⟨y,v,rfl⟩ := m.1 _ t
      rw [u.subAgrees c _ v]
      rcases (V.mem_succ _ _).mp v with r|rfl
      · rw [← z _ r]
        exact .inl (d.2 _ r).2
      exact .inr rfl
    rintro (t|rfl)
    · obtain ⟨y,v,rfl⟩ := d.1 _ t
      have r := (V.mem_succ _ _).mpr (.inl v)
      rw [z _ v,← u.subAgrees c _ r]
      exact (m.2 _ r).2
    rw [← u.subAgrees c _ l]
    exact (m.2 _ l).2
  exact eq ▸ u

theorem subtreeCopy.fixedTarget (c : subtreeCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (e : Elementary V X Y b) (tx : V.isTrans X) (ty : V.isTrans Y)
    (qx : V.mem (V.app L V.empty) X)
    (dx : V.mem D X)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x) :
    fixedRoom V Y V.omega V.empty (V.app f I) E (V.app f J)
      (V.app b π) (V.app b (V.app L V.empty)) (V.app b D) ∧
    V.mem π X ∧ (∀ x, V.mem x (V.app (V.app f L) V.empty) → V.app b x = x) := by
  have w := V.laws.infinity.1.1
  have tq := c.placed.tree.diagram.ranks _ w
  have h := c.placed.hull.c
  obtain ⟨ρ,m,o⟩ := c.enumerateCollapse
  obtain ⟨s,z,ex,eq⟩ := l.liftFixed e tx ty q tq qx h.transitive h.count m o
  have lt := (l.2 _ w).1
  have wx := tx _ qx _ q.omega
  have px := tx _ qx _ (q.small.map (chartCount.subset h.count lt)
    (fun _ r => (q.small.contains h.transitive h.count).1 _ (lt _ r))
    c.rootMap.1 (fun _ u => u))
  have i := (h.maps.1.2 _ c.placed.order).1
  have a := (h.maps.1.2 _ c.placed.arrows).1
  have d : fixedRoom V X V.omega V.empty (V.app f I) E (V.app f J) π (V.app L V.empty) D :=
    fun x _ => tree x
  have im := d.image e tx ty wx (tx _ wx _ w) (s _ i) ex (s _ a) px qx dx
  have nat := actual_selected_omega_fixed e tx ty wx
  rw [nat.1,nat.2 _ w,z _ i,eq,z _ a] at im
  exact ⟨im,px,fun _ u => z _ (lt _ u)⟩

theorem chartRoster.subShiftedMember (r : chartRoster V L I J f E π R W)
    (c : subtreeCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (kw : V.mem k V.omega) (j₁ : StageArrow V J V.empty k j)
    (e : Elementary V X Y b) (tx : V.isTrans X) (ty : V.isTrans Y)
    (qx : V.mem (V.app L V.empty) X)
    (target : V.app b (V.app L V.empty) = V.app L k)
    (restrict : ∀ i, V.mem i (V.app L V.empty) → V.app b i = V.app j i)
    (dx : V.mem D X)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x) :
    V.mem (V.app W k) (V.app b D) := by
  obtain ⟨h,px,z⟩ := c.fixedTarget l q e tx ty qx dx tree
  have y := (e.1.2 _ qx).1
  rw [target] at h y
  apply (h _ (ty _ y _ (r.subMembers c l q kw))).mpr
  obtain ⟨_,_,_,_,j',ρ,Q,_,_,_,_,j₂,p,u,_,v,_⟩ := r.2 _ kw
  have d := c.placed.tree
  have w := V.laws.infinity.1.1
  have a := d.diagram.admissible _ _ _ w kw (d.root _ kw) j₁
  rw [← d.diagram.unique _ _ _ _ j₁ j₂] at p
  rw [← map_at d.levels u] at v
  apply fixedOnPairs v
  intro i y r₁
  obtain ⟨t,z₁,z₂⟩ := (p i y).mp r₁
  have t' := pair_domain c.rootMap.1 z₁
  have b₁ := e.atPair tx ty px z₁
  rw [z _ t'.1,restrict _ t'.2,map_at a.1 z₂] at b₁
  exact b₁

theorem fixedOver.subAtNode {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : subtreeCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (kw : V.mem k V.omega) (a : StageArrow V J' V.empty k b) :
    V.mem (V.app W k) (V.app b D) ∧
    fixedMeasure V (V.app L' k) (V.app b D) (V.app b Z) (V.app b θ) (V.app b μ) ∧
    V.mem (V.app (V.app b μ) (V.app W k)) (V.app L' k) ∧
    V.Ordinal (V.app (V.app b μ) (V.app W k)) := by
  have z := V.laws.infinity.1.1
  have u := c.placed.tree.root k kw
  obtain ⟨j,j₁⟩ := c.placed.tree.diagram.arrow _ _ z kw u
  obtain ⟨s,g⟩ := d.acts _ _ _ _ z kw u j₁ a
  have h := d.outer.admissible _ _ _ z kw u a
  have x := d.outer.ranks _ z
  have y := d.outer.ranks _ kw
  have w := r.subShiftedMember c l q kw j₁ h x y d.start s g m.nodes tree
  have f := m.shift h x y
  have p := (f.rank.2 _ w).1
  exact ⟨w,f,y _ f.height _ p,ord_mem f.ordinal p⟩

theorem fixedOver.subAcross {b' J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : subtreeCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega) (kl : V.atPair I k ℓ)
    (a : StageArrow V J' V.empty k b) (a' : StageArrow V J' V.empty ℓ b')
    (h : StageArrow V J' k ℓ j') :
    V.mem (V.app (V.app b' μ) (V.app W ℓ))
      (V.app j' (V.app (V.app b μ) (V.app W k))) := by
  have z := V.laws.infinity.1.1
  have g := c.placed.tree
  obtain ⟨j,t⟩ := g.diagram.arrow k ℓ kw lw (.inr kl)
  have u := d.acts _ _ _ _ kw lw (.inr kl) t h
  have e := d.outer.admissible _ _ _ kw lw (.inr kl) h
  have x := d.outer.ranks _ kw
  have y := d.outer.ranks _ lw
  have v := d.outer.cocycle _ _ _ _ _ _ z kw lw (g.root _ kw) (.inr kl) a h a'
  obtain ⟨p,o,_⟩ := d.subAtNode r c l q m tree kw a
  obtain ⟨p',o',_⟩ := d.subAtNode r c l q m tree lw a'
  have t' := e.atPair x y o.graph (o.rank.2 _ p).2
  rw [← v _ m.graph,u.2 _ (r.subMembers c l q kw)] at t'
  have w := (pair_domain o'.rank t').1
  exact o'.down _ _ (o'.rank.2 _ p').2 _ _ t'
    ((o'.order _ p' _ w).mpr (r.subAllArrows c l q kw lw kl t))

theorem fixedOver.subRead {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : subtreeCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (kw : V.mem k V.omega) (a : StageArrow V J' V.empty k b) (t : V.obj) :
    fixedRead V J' μ W V.empty k t ↔ t = V.app (V.app b μ) (V.app W k) := by
  have u := d.outer.admissible _ _ _ V.laws.infinity.1.1 kw (c.placed.tree.root _ kw) a
  obtain ⟨w,o,_⟩ := d.subAtNode r c l q m tree kw a
  constructor
  · rintro ⟨j,g,x,v,p,m',r'⟩
    rw [d.outer.unique _ _ _ _ v a] at p
    rw [← map_at u.1 p,← map_at r.1.choose_spec m'] at r'
    exact (map_at o.rank r').symm
  rintro rfl
  exact ⟨_,_,_,a,(u.1.2 _ m.graph).2,(r.1.choose_spec.2 _ kw).2,(o.rank.2 _ w).2⟩

theorem fixedOver.subSequence {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : subtreeCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    : ∃ α, fixedDrop V L' I J' U' α ∧
      ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
        V.app α k = V.app (V.app b μ) (V.app W k) := by
  have a k kw := d.outer.arrow _ k V.laws.infinity.1.1 kw (c.placed.tree.root k kw)
  obtain ⟨B,t⟩ := V.relate V.omega (V.sUnion U')
    (push J' (push μ (push W (V.env V.empty))))
    (fun s => fixedRead V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold fixedRead StageArrow; sets16410)
  change V.Rel V.omega (V.sUnion U') B (fixedRead V J' μ W V.empty) at t
  obtain ⟨α,g,f⟩ := select t (by
    intro k kw
    obtain ⟨b,v⟩ := a _ kw
    have u := d.subAtNode r c l q m tree kw v
    exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(d.levels.2 _ kw).1,u.2.2.1⟩,
      (d.subRead r c l q m tree kw v _).mpr rfl⟩)
  have eq k b (kw : V.mem k V.omega) (v : StageArrow V J' V.empty k b) :=
    (d.subRead r c l q m tree kw v _).mp (f _ kw)
  refine ⟨α,⟨g,?_,?_⟩,eq⟩
  · intro k kw
    obtain ⟨b,v⟩ := a _ kw
    rw [eq _ _ kw v]
    exact (d.subAtNode r c l q m tree kw v).2.2
  intro k i j kw iw h u
  obtain ⟨b,v⟩ := a _ kw
  obtain ⟨b',v'⟩ := a _ iw
  rw [eq _ _ kw v,eq _ _ iw v']
  exact d.subAcross r c l q m tree kw iw h v v' u

theorem fixedOver.subGame {J' : V.obj} {req : copyRequest V} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : subtreeCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L' V.empty = V.app H κ)
    (u : chartRequest req L I J f E π) :
    ((∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
      OriginalGoodAttemptLimit V req.stages req.order req.root req.target) ∨
    ∃ Z θ μ α, fixedMeasure V (V.app L' V.empty) req.attempts Z θ μ ∧
      fixedDrop V L' I J' U' α ∧
      ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
        V.mem (V.app W k) (V.app b req.attempts) ∧
        V.app α k = V.app (V.app b μ) (V.app W k) := by
  by_cases n : ∃ σ, copyGameBranch V req.attempts req.edges σ
  · obtain ⟨σ,m,b⟩ := n
    have a := req.valid
    exact .inl ⟨⟨σ,m,b⟩,actual_attempt_branch_elementary_limit req.original.choose_spec
      req.forward a.nodes a.order m b a.stages.choose_spec a.enums a.unique a.region.choose_spec⟩
  obtain ⟨θ,g,o,m,t⟩ := ranked_attempt_tree (M:=V) (R:=req.attempts) (μ:=req.edges) n
  obtain ⟨i,_,j,_,_,y,_,tree,_⟩ := u
  rw [i,j,y] at tree
  obtain ⟨D,Z,tn,te,_⟩ := c.attempts l
  have eq := V.laws.ext D req.attempts (fun z => (tn z).trans (tree z).symm)
  subst D
  have w := c.placed.hull.c
  have b := (q.small.contains w.transitive w.count).1
  have z := c.placed.tree.diagram.ranks _ V.laws.infinity.1.1
  have a := d.start
  rw [x] at a
  have u' := rank_subset_mem v a (show V.sub req.attempts (V.app L V.empty) from
    fun _ p => q.small.attempt z q.omega w.count b l ((tree _).mp p))
  obtain ⟨Z',θ',μ,s⟩ := fixedTreeRank h v u' te o m (by
    intro p q' p₁ q₁ pq
    exact t _ _ p₁ q₁ ((req.valid.order _ _ p₁ q₁).mpr ((te _ _).mp pq).2.2))
  rw [← x] at s
  obtain ⟨α,p,e⟩ := d.subSequence r c l q s tree
  exact .inr ⟨_,_,_,_,s,p,fun _ _ k b' => ⟨(d.subAtNode r c l q s tree k b').1,e _ _ k b'⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
