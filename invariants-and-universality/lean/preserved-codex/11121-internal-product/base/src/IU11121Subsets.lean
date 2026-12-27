import IU11121Interpreter

/-! A bounded separation name for every formula. The same name bound
gives Power Set by a second separation on an image of a ground set. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)


theorem dPush (V : ZFCModel.{0}) (φ : Formula) (E p u : ℕ) (ι : ℕ → ℕ) :
    V.D (fun s => Interpret V (s E) (push (s u) (fun i => s (ι i))) φ (s p)) := by
  refine (dInterpret V φ E p (push u ι)).congr ?_
  intro s
  have h : (fun i => s (push u ι i)) = push (s u) (fun i => s (ι i)) := by
    funext i
    cases i <;> rfl
  rw [h]

theorem subset_code (a T : V.obj) (hT : V.Product (childBound V a) A.carrier T)
    (φ : Formula) (s : ℕ → V.obj) :
    ∃ n, V.mem n (V.power T) ∧ ∀ u p, V.atPair n u p ↔
      Entry R p u a ∧ Forces R (push u s) φ p := by
  have d : V.D (fun t => ∃ u p, t 0 = V.ordered u p ∧ Reads V (t 1) p u (t 2) ∧
      Interpret V (t 1) (push u (fun i => t (i+3))) φ p) := by
    apply D.some
    apply D.some
    exact (D.orderedEq V 2 1 0).both ((dReads V 3 0 1 4).both
      (dPush V φ 3 0 1 (fun i => i+5)))
  obtain ⟨n,h⟩ := V.cut T (push A.edges (push a s)) _ d
  refine ⟨n,(V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),?_⟩
  intro u p
  constructor
  · intro m
    obtain ⟨_,v,q,e,r,f⟩ := (h _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    have w := (reads_iff A (p := p) (a := u) (b := a)).mp r
    obtain ⟨t,pt,_⟩ := w
    exact ⟨(reads_iff A).mp r,(interpret_iff A φ _ pt.1).mp f⟩
  · rintro ⟨r,f⟩
    obtain ⟨t,l,e⟩ := r
    exact (h _).mpr ⟨(product_entry hT _ _).mpr
      ⟨childBound_has e,(A.valid _).mpr l.1⟩,u,p,rfl,(reads_iff A).mpr ⟨t,l,e⟩,
      (interpret_iff A φ _ l.1).mpr f⟩

theorem subset_valued (a T : V.obj) (hT : V.Product (childBound V a) A.carrier T)
    (φ : Formula) (s : ℕ → g.Domain) :
    ∃ n, V.mem n (V.power T) ∧ ∀ z, g.mem z (g.name n) ↔
      g.mem z (g.name a) ∧ φ.holds g.mem (push z s) := by
  obtain ⟨t,rfl⟩ := as_env g s
  obtain ⟨n,small,code⟩ := subset_code A _ _ hT φ t
  refine ⟨n,small,fun z => (g.members z n).trans ?_⟩
  constructor
  · rintro ⟨u,p,hp,m,rfl⟩
    obtain ⟨⟨q,pq,eq⟩,f⟩ := (code _ _).mp m
    rw [← on_push]
    exact ⟨(g.members _ _).mpr ⟨u,q,g.weaker _ hp _ pq,eq,rfl⟩,
      (g.truth _ _).mpr ⟨p,hp,f⟩⟩
  · rintro ⟨m,f⟩
    obtain ⟨u,q,hq,eq,rfl⟩ := (g.members z a).mp m
    rw [← on_push] at f
    obtain ⟨p,hp,k⟩ := (g.truth _ _).mp f
    obtain ⟨r,hr,rp,rq⟩ := g.directed _ hp _ hq
    exact ⟨u,r,hr,(code _ _).mpr ⟨⟨q,rq,eq⟩,monotone R _ _ k rp⟩,rfl⟩

include A
theorem separation (φ : Formula) (s : ℕ → g.Domain) (x : g.Domain) :
    ∃ y, ∀ z, g.mem z y ↔ g.mem z x ∧ φ.holds g.mem (push z s) := by
  obtain ⟨a,rfl⟩ := as_name g x
  obtain ⟨T,t⟩ := V.cartesian (childBound V a) A.carrier
  obtain ⟨n,_,h⟩ := subset_valued A g a T t φ s
  exact ⟨_,h⟩

theorem power (x : g.Domain) :
    ∃ y, ∀ z, g.mem z y ↔ ∀ w, g.mem w z → g.mem w x := by
  obtain ⟨a,rfl⟩ := as_name g x
  obtain ⟨T,t⟩ := V.cartesian (childBound V a) A.carrier
  obtain ⟨Y,hY⟩ := image A g (V.power T)
  obtain ⟨Z,hZ⟩ := separation A g (Syntax.subset 0 1) (fun _ => g.name a) Y
  refine ⟨Z,fun z => (hZ _).trans ⟨fun h => h.2,fun sub => ⟨(hY _).mpr ?_,sub⟩⟩⟩
  obtain ⟨n,hn,f⟩ := subset_valued A g a T t (.mem 0 1) (fun _ => z)
  refine ⟨n,hn,extensional A g _ _ fun w => (f w).trans ?_⟩
  exact ⟨fun h => h.2,fun h => ⟨sub w h,h⟩⟩

theorem union (x : g.Domain) :
    ∃ y, ∀ z, g.mem z y ↔ ∃ w, g.mem w x ∧ g.mem z w := by
  obtain ⟨a,rfl⟩ := as_name g x
  obtain ⟨D,t,m⟩ := ground_transitive_cover V a
  obtain ⟨Y,hY⟩ := image A g D
  obtain ⟨Z,hZ⟩ := separation A g (Syntax.ex (Syntax.both (.mem 0 2) (.mem 1 0))) (fun _ => g.name a) Y
  have e (z : g.Domain) : g.mem z Z ↔ g.mem z Y ∧ ∃ w, g.mem w (g.name a) ∧ g.mem z w := by
    apply (hZ _).trans
    apply and_congr_right
    intro _
    change (¬ ∀ w, ¬ (¬ (g.mem w (g.name a) → ¬ g.mem z w))) ↔ _
    simp only [not_forall,not_not,exists_prop]
  refine ⟨Z,fun z => (e z).trans ⟨And.right,fun h => ⟨(hY z).mpr ?_,h⟩⟩⟩
  obtain ⟨w,mw,mz⟩ := h
  obtain ⟨u,p,hp,xu,rfl⟩ := (g.members w a).mp mw
  obtain ⟨v,q,hq,uv,rfl⟩ := (g.members z u).mp mz
  have uD := trans_child (R := R) t m (p := p) ⟨p,self (g.valid _ hp),xu⟩
  exact ⟨v,trans_child (R := R) t uD (p := q) ⟨q,self (g.valid _ hq),uv⟩,rfl⟩

end IU11121.Extension
