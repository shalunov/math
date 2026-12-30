import OrdinalFacts16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/- Narrow independent version of the initial comparison from the preserved
SharpTermSupportOrderCompare, SharpTermSupportOrderEmbedding and the first
section of SharpActualTermSupportLevel. Names are separate for coexistence
with the original chapter. Only the prelude model library is used. -/



structure SharpEMInitialOrderGraph (V : ZFCModel.{0}) (A θ R : V.obj) : Prop where
  graph : ∀ p, V.mem p R → ∃ a b, V.mem a A ∧ V.mem b θ ∧ p = V.ordered a b
  order : ∀ a b x y, V.atPair R a x → V.atPair R b y →
    (V.mem a b ↔ V.mem x y)
  downA : ∀ a x, V.atPair R a x → ∀ b, V.mem b A → V.mem b a → ∃ y, V.atPair R b y
  downθ : ∀ a x, V.atPair R a x → ∀ y, V.mem y θ → V.mem y x → ∃ b, V.atPair R b y

theorem sharp_em_initial_order_fields {A θ R a b : V.obj} (h : SharpEMInitialOrderGraph V A θ R)
    (e : V.atPair R a b) : V.mem a A ∧ V.mem b θ := by
  obtain ⟨x,y,xa,yt,eq⟩ := h.graph _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact ⟨xa,yt⟩

theorem sharp_em_initial_order_common_domain {A θ R Q : V.obj} (o : V.Ordinal θ)
    (h : SharpEMInitialOrderGraph V A θ R) (q : SharpEMInitialOrderGraph V A θ Q)
    {a x y : V.obj} (ax : V.atPair R a x) (ay : V.atPair Q a y) : x = y := by
  let bad (b : V.obj) := ∃ u v, V.atPair R b u ∧ V.atPair Q b v ∧ u ≠ v
  obtain ⟨D,rd⟩ := V.cut A (push R (V.env Q))
    (fun s => ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ u ≠ v)
    (by int16410)
  change ∀ b, V.mem b D ↔ V.mem b A ∧ bad b at rd
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,bd,min⟩ := V.laws.foundation D (nonempty_set ((rd a).mpr
    ⟨(sharp_em_initial_order_fields h ax).1,x,y,ax,ay,ne⟩))
  obtain ⟨_,u,v,bu,bv,uv⟩ := (rd b).mp bd
  have uθ := (sharp_em_initial_order_fields h bu).2
  have vθ := (sharp_em_initial_order_fields q bv).2
  rcases o.2.2 _ _ uθ vθ with e|lt|gt
  · exact uv e
  · obtain ⟨d,dv⟩ := q.downθ _ _ bv u uθ lt
    have db := (q.order _ _ _ _ dv bv).mpr lt
    obtain ⟨w,dw⟩ := h.downA _ _ bu d (sharp_em_initial_order_fields q dv).1 db
    have w_u := (h.order _ _ _ _ dw bu).mp db
    have wu : w ≠ u := fun e => IU16410.not_self V _ (e ▸ w_u)
    exact min d db ((rd d).mpr ⟨(sharp_em_initial_order_fields h dw).1,w,u,dw,dv,wu⟩)
  · obtain ⟨d,du⟩ := h.downθ _ _ bu v vθ gt
    have db := (h.order _ _ _ _ du bu).mpr gt
    obtain ⟨w,dw⟩ := q.downA _ _ bv d (sharp_em_initial_order_fields h du).1 db
    have w_v := (q.order _ _ _ _ dw bv).mp db
    have vw : v ≠ w := fun e => IU16410.not_self V _ (e.symm ▸ w_v)
    exact min d db ((rd d).mpr ⟨(sharp_em_initial_order_fields q dw).1,v,w,du,dw,vw⟩)

theorem sharp_em_initial_order_cross {A ℓ θ R Q : V.obj}
    (sub : V.sub A ℓ) (oℓ : V.Ordinal ℓ) (oθ : V.Ordinal θ)
    (h : SharpEMInitialOrderGraph V A θ R) (q : SharpEMInitialOrderGraph V A θ Q)
    {a b x y : V.obj} (ax : V.atPair R a x) (byQ : V.atPair Q b y) :
    (V.mem a b ↔ V.mem x y) := by
  have ai := sub _ (sharp_em_initial_order_fields h ax).1
  have bi := sub _ (sharp_em_initial_order_fields q byQ).1
  rcases oℓ.2.2 _ _ ai bi with e|ab|ba
  · subst b
    have ee := sharp_em_initial_order_common_domain oθ h q ax byQ
    exact ⟨fun mem => (IU16410.not_self V _ mem).elim,fun mem => (IU16410.not_self V _ (ee.symm ▸ mem)).elim⟩
  · obtain ⟨w,aw⟩ := q.downA _ _ byQ a (sharp_em_initial_order_fields h ax).1 ab
    have wx := sharp_em_initial_order_common_domain oθ h q ax aw
    exact wx.symm ▸ q.order _ _ _ _ aw byQ
  · obtain ⟨w,bw⟩ := h.downA _ _ ax b (sharp_em_initial_order_fields q byQ).1 ba
    have wy := sharp_em_initial_order_common_domain oθ h q bw byQ
    have yx : V.mem y x := wy ▸ (h.order _ _ _ _ bw ax).mp ba
    exact ⟨fun a_b => (IU16410.not_self V _ ((ord_mem oℓ bi).1 _ a_b _ ba)).elim,
      fun x_y => (IU16410.not_self V _ ((ord_mem oθ (sharp_em_initial_order_fields q byQ).2).1 _ x_y _ yx)).elim⟩


theorem sharp_em_initial_order_definable (V : ZFCModel.{0}) (A θ R : Nat) :
    V.D (fun s => SharpEMInitialOrderGraph V (s A) (s θ) (s R)) := by
  let f (s : Nat → V.obj) :=
    (∀ p, V.mem p (s R) → ∃ a b, V.mem a (s A) ∧ V.mem b (s θ) ∧ p = V.ordered a b) ∧
    (∀ a b x y, V.atPair (s R) a x → V.atPair (s R) b y →
      (V.mem a b ↔ V.mem x y)) ∧
    (∀ a x, V.atPair (s R) a x → ∀ b, V.mem b (s A) → V.mem b a → ∃ y, V.atPair (s R) b y) ∧
    (∀ a x, V.atPair (s R) a x → ∀ y, V.mem y (s θ) → V.mem y x → ∃ b, V.atPair (s R) b y)
  have df : V.D f := by dsimp [f]; int16410
  exact D.congr df (fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.graph,h.order,h.downA,h.downθ⟩⟩)

theorem sharp_em_initial_order_graph_maximal {A ℓ θ : V.obj}
    (sub : V.sub A ℓ) (ol : V.Ordinal ℓ) (ot : V.Ordinal θ) :
    ∃ H, SharpEMInitialOrderGraph V A θ H ∧
      (∀ Q, SharpEMInitialOrderGraph V A θ Q → V.sub Q H) := by
  obtain ⟨P,pp⟩ := V.cartesian A θ
  obtain ⟨C,cc⟩ := V.cut (V.power P) (push A (V.env θ))
    (fun s => SharpEMInitialOrderGraph V (s 1) (s 2) (s 0)) (sharp_em_initial_order_definable V 1 2 0)
  let H := V.sUnion C
  have row (x y : V.obj) : V.atPair H x y ↔ ∃ Q, SharpEMInitialOrderGraph V A θ Q ∧ V.atPair Q x y := by
    change V.mem (V.ordered x y) (V.sUnion C) ↔ _
    rw [V.laws.union_spec]
    exact ⟨fun ⟨Q,qc,h⟩ => ⟨Q,((cc _).mp qc).2,h⟩,fun ⟨Q,q,h⟩ => by
      have ps : V.sub Q P := by
        intro u hu
        obtain ⟨a,b,aa,bt,rfl⟩ := q.graph u hu
        exact (pp _).mpr ⟨a,b,aa,bt,rfl⟩
      exact ⟨Q,(cc _).mpr ⟨(V.laws.power_spec _ _).mpr ps,q⟩,h⟩⟩
  refine ⟨H,⟨?_,?_,?_,?_⟩,?_⟩
  · intro p ph
    obtain ⟨Q,qc,h⟩ := (V.laws.union_spec _ _).mp ph
    exact ((cc _).mp qc).2.graph p h
  · intro a b x y ax byH
    obtain ⟨Q,q,aq⟩ := (row a x).mp ax
    obtain ⟨R,r,br⟩ := (row b y).mp byH
    exact sharp_em_initial_order_cross sub ol ot q r aq br
  · intro a x ax b ba lt
    obtain ⟨Q,q,aq⟩ := (row a x).mp ax
    obtain ⟨y,byQ⟩ := q.downA a x aq b ba lt
    exact ⟨y,(row b y).mpr ⟨Q,q,byQ⟩⟩
  · intro a x ax y yt lt
    obtain ⟨Q,q,aq⟩ := (row a x).mp ax
    obtain ⟨b,byQ⟩ := q.downθ a x aq y yt lt
    exact ⟨b,(row b y).mpr ⟨Q,q,byQ⟩⟩
  · intro Q q p ph
    obtain ⟨x,y,_,_,rfl⟩ := q.graph p ph
    exact (row x y).mpr ⟨Q,q,ph⟩

theorem sharp_em_initial_order_total_side {A ℓ θ H : V.obj}
    (sub : V.sub A ℓ) (ol : V.Ordinal ℓ) (ot : V.Ordinal θ)
    (h : SharpEMInitialOrderGraph V A θ H)
    (max : ∀ Q, SharpEMInitialOrderGraph V A θ Q → V.sub Q H) :
    (∀ a, V.mem a A → ∃ b, V.atPair H a b) ∨
      (∀ b, V.mem b θ → ∃ a, V.atPair H a b) := by
  classical
  by_cases dom : ∀ a, V.mem a A → ∃ b, V.atPair H a b
  · exact .inl dom
  right
  apply Classical.byContradiction
  intro ran
  have d0 : ∃ a, V.mem a A ∧ ¬ ∃ b, V.atPair H a b := by
    exact Classical.byContradiction fun none => dom (fun a aa => Classical.byContradiction fun no => none ⟨a,aa,no⟩)
  have r0 : ∃ b, V.mem b θ ∧ ¬ ∃ a, V.atPair H a b := by
    exact Classical.byContradiction fun none => ran (fun b bt => Classical.byContradiction fun no => none ⟨b,bt,no⟩)
  obtain ⟨D,rd⟩ := V.cut A (V.env H) (fun s => ¬ ∃ b, V.atPair (s 1) (s 0) b) (by int16410)
  obtain ⟨W,rw⟩ := V.cut θ (V.env H) (fun s => ¬ ∃ a, V.atPair (s 1) a (s 0)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x A ∧ ¬ ∃ b, V.atPair H x b at rd
  change ∀ x, V.mem x W ↔ V.mem x θ ∧ ¬ ∃ a, V.atPair H a x at rw
  obtain ⟨a,ha,amin⟩ := V.laws.foundation D (nonempty_set ((rd _).mpr (Classical.choose_spec d0)))
  obtain ⟨b,hb,bmin⟩ := V.laws.foundation W (nonempty_set ((rw _).mpr (Classical.choose_spec r0)))
  obtain ⟨aa,ad⟩ := (rd _).mp ha
  obtain ⟨bt,br⟩ := (rw _).mp hb
  have before (x y : V.obj) (xy : V.atPair H x y) : V.mem x a ∧ V.mem y b := by
    obtain ⟨xa,yt⟩ := sharp_em_initial_order_fields h xy
    refine ⟨?_,?_⟩
    · rcases ol.2.2 _ _ (sub _ xa) (sub _ aa) with e|e|e
      · exact (ad ⟨y,e ▸ xy⟩).elim
      · exact e
      · exact (ad (h.downA _ _ xy a aa e)).elim
    · rcases ot.2.2 _ _ yt bt with e|e|e
      · exact (br ⟨x,e ▸ xy⟩).elim
      · exact e
      · exact (br (h.downθ _ _ xy b bt e)).elim
  let pa := V.ordered a b
  let Q := V.sUnion (V.pair H (V.singleton pa))
  have qa (p : V.obj) : V.mem p Q ↔ V.mem p H ∨ p = pa := by
    change V.mem p (V.sUnion (V.pair H (V.singleton pa))) ↔ _
    rw [V.laws.union_spec]
    exact ⟨fun ⟨v,vp,pv⟩ => by
      rcases (V.laws.pair_spec _ _ _).mp vp with rfl|rfl
      · exact .inl pv
      · exact .inr (((V.laws.pair_spec _ _ _).mp pv).elim id id),
      fun h => h.elim (fun pH => ⟨H,(V.laws.pair_spec _ _ _).mpr (.inl rfl),pH⟩)
        (fun e => ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl e)⟩)⟩
  have qr (x y : V.obj) : V.atPair Q x y ↔ V.atPair H x y ∨ x = a ∧ y = b :=
    (qa _).trans (or_congr Iff.rfl ⟨fun e => ordered_inj (M := V) e,fun ⟨hx,hy⟩ => by rw [hx,hy]⟩)
  have q : SharpEMInitialOrderGraph V A θ Q := by
    refine ⟨?_,?_,?_,?_⟩
    · intro p pq
      rcases (qa p).mp pq with hH|rfl
      · exact h.graph p hH
      · exact ⟨a,b,aa,bt,rfl⟩
    · intro x y u v xu yv
      rcases (qr _ _).mp xu with xH|⟨rfl,rfl⟩ <;> rcases (qr _ _).mp yv with yH|⟨rfl,rfl⟩
      · exact h.order _ _ _ _ xH yH
      · exact ⟨fun _ => (before _ _ xH).2,fun _ => (before _ _ xH).1⟩
      · exact ⟨fun h0 => (IU16410.not_self V _ ((ord_mem ol (sub _ (sharp_em_initial_order_fields h yH).1)).1 _ h0 _
          (before _ _ yH).1)).elim,
          fun h0 => (IU16410.not_self V _ ((ord_mem ot (sharp_em_initial_order_fields h yH).2).1 _ h0 _
            (before _ _ yH).2)).elim⟩
      · exact ⟨fun h0 => (IU16410.not_self V _ h0).elim,fun h0 => (IU16410.not_self V _ h0).elim⟩
    · intro x u xu y ya yx
      have res : ∃ v, V.atPair H y v := by
        rcases (qr _ _).mp xu with xH|⟨rfl,rfl⟩
        · exact h.downA _ _ xH y ya yx
        · apply Classical.byContradiction
          intro no
          exact amin _ yx ((rd _).mpr ⟨ya,no⟩)
      obtain ⟨v,yr⟩ := res
      exact ⟨v,(qr _ _).mpr (.inl yr)⟩
    · intro x u xu v vt vu
      have res : ∃ y, V.atPair H y v := by
        rcases (qr _ _).mp xu with xH|⟨rfl,rfl⟩
        · exact h.downθ _ _ xH v vt vu
        · apply Classical.byContradiction
          intro no
          exact bmin _ vu ((rw _).mpr ⟨vt,no⟩)
      obtain ⟨y,yr⟩ := res
      exact ⟨y,(qr _ _).mpr (.inl yr)⟩
  exact ad ⟨b,max Q q _ ((qa _).mpr (.inr rfl))⟩


/-- Each internally countable subset of an ordinal embeds increasingly into
the original uncountable ordinal. The embedding is a set within the same model. -/
theorem sharp_em_bounded_embedding {A ℓ θ : V.obj}
    (sub : V.sub A ℓ) (ol : V.Ordinal ℓ) (ot : V.Ordinal θ)
    (small : V.AtMost A V.omega) (large : ¬ V.AtMost θ V.omega) :
    ∃ F b, V.mem b θ ∧ V.Map F A θ ∧ V.InjOn F A ∧
      (∀ a b, V.mem a A → V.mem b A → (V.mem a b ↔ V.mem (V.app F a) (V.app F b))) ∧
      ∀ a, V.mem a A → V.mem (V.app F a) b := by
  obtain ⟨H,h,max⟩ := sharp_em_initial_order_graph_maximal sub ol ot
  have uniqueSource (a x y : V.obj) (ax : V.atPair H a x) (ay : V.atPair H a y) : x = y :=
    sharp_em_initial_order_common_domain ot h h ax ay
  have uniqueTarget (a b x : V.obj) (ax : V.atPair H a x) (bx : V.atPair H b x) : a = b := by
    have o := ol.2.2 _ _ (sub _ (sharp_em_initial_order_fields h ax).1) (sub _ (sharp_em_initial_order_fields h bx).1)
    exact o.elim id (fun t => t.elim
      (fun lt => (IU16410.not_self V _ ((h.order _ _ _ _ ax bx).mp lt)).elim)
      (fun gt => (IU16410.not_self V _ ((h.order _ _ _ _ bx ax).mp gt)).elim))
  have notOnto : ¬ ∀ b, V.mem b θ → ∃ a, V.atPair H a b := by
    intro onto
    obtain ⟨R,rel⟩ := V.relate θ A (V.env H) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
    change V.Rel θ A R (fun b a => V.atPair H a b) at rel
    obtain ⟨fm,fr⟩ := rel.map (fun b bt => by
      obtain ⟨a,ab⟩ := onto b bt
      exact ⟨a,(sharp_em_initial_order_fields h ab).1,ab,fun z _ zb => uniqueTarget _ _ _ zb ab⟩)
    have inj : V.InjOn R θ := by
      intro b c bt ct eq
      exact uniqueSource _ _ _ (fr _ bt) (eq.symm ▸ fr _ ct)
    exact large (ZFCModel.trans ⟨R,fm,inj⟩ small)
  have dom : ∀ a, V.mem a A → ∃ b, V.atPair H a b :=
    (sharp_em_initial_order_total_side sub ol ot h max).elim id (fun onto => (notOnto onto).elim)
  have gap : ∃ b, V.mem b θ ∧ ¬ ∃ a, V.atPair H a b := by
    apply Classical.byContradiction
    intro g
    apply notOnto
    intro b bθ
    apply Classical.byContradiction
    intro e
    exact g ⟨b,bθ,e⟩
  obtain ⟨b,bθ,no⟩ := gap
  obtain ⟨F,rel⟩ := V.relate A θ (V.env H) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel A θ F (fun a b => V.atPair H a b) at rel
  obtain ⟨fm,fr⟩ := rel.map (fun a aa => by
    obtain ⟨b,ab⟩ := dom a aa
    exact ⟨b,(sharp_em_initial_order_fields h ab).2,ab,fun y _ ay => uniqueSource _ _ _ ay ab⟩)
  have inj : V.InjOn F A := by
    intro a b aa ba eq
    exact uniqueTarget _ _ _ (fr _ aa) (eq.symm ▸ fr _ ba)
  refine ⟨F,b,bθ,fm,inj,fun a b aa ba => h.order _ _ _ _ (fr a aa) (fr b ba),?_⟩
  intro a aa
  rcases ot.2.2 _ _ (fm.2 a aa).1 bθ with eq|lt|gt
  · exact (no ⟨a,eq ▸ fr a aa⟩).elim
  · exact lt
  · exact (no (h.downθ _ _ (fr a aa) _ bθ gt)).elim

end IU13B2.Dyadic.InternalTree.Loom
