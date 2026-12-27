import IU13BDyLimit

/-! The point map and the canonical right inverse are sets of the model. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

theorem point (s : Setup L J F) (w : Path L J F x u) :
    ∃ p, Tight L u p p ∧ Inside M L.order u p := by
  obtain ⟨p,q,h⟩ := limits s w
  obtain rfl := no_gap s w h
  exact ⟨p,h,h.2.2.2.1⟩

theorem location (s : Setup L J F) (w : Path L J F x u) (h : Inside M L.order u y) :
    Tight L u y y := by
  have l := s.valid
  obtain ⟨p,k,_⟩ := point s w
  have my : M.mem y L.X := by
    rcases (h _ _ _ w.2.1).1 with r'|r'
    · exact r' ▸ l.zero
    · exact (less l r').2
  rcases l.total _ _ my k.1 with rfl|e|e
  · exact k
  · obtain ⟨i,a,b,m,z⟩ := k.2.2.2.2.1 _ e
    exact (not_back l z (h i a b m).1).elim
  · obtain ⟨i,a,b,m,z⟩ := k.2.2.2.2.2 _ e
    exact (not_back l z (h i a b m).2).elim

theorem single (s : Setup L J F) (w : Path L J F x u) (w' : Path L J F x v)
    (h : Inside M L.order u p) (k : Inside M L.order v q) : p = q := by
  apply no_gap s w
  have t' : Inside M L.order u q := fun i a b m =>
    k _ _ _ (match_row s w w' i (info s w m).1 (.self _ _ _) _ _ m)
  have d := location s w h
  have e := location s w t'
  have pq : L.le p q := by
    apply to_left s.valid d.1 e.1
    intro z
    obtain ⟨i,a,b,m,r'⟩ := d.2.2.2.2.1 _ z
    exact not_back s.valid r' (t' i a b m).1
  exact ⟨d.1,e.1,pq,fun i a b m => ⟨(h _ _ _ m).1,(t' _ _ _ m).2⟩,
    d.2.2.2.2.1,e.2.2.2.2.2⟩

structure Expansion (L : Line M) (I J F f : M.obj) : Prop where
  setup : Setup L J F
  segment : Segment M L.X L.order L.z L.o I
  map : M.Map f (M.power M.omega) I
  value : ∀ x, real M x → ∃ u, Path L J F x u ∧ Inside M L.order u (M.app f x)

structure Section (L : Line M) (I J F f g : M.obj) : Prop where
  exp : Expansion L I J F f
  map : M.Map g I (M.power M.omega)
  right : ∀ y, M.mem y I → M.app f (M.app g y) = y
  digits : ∀ y, M.mem y I → ∃ u, Path L J F (M.app g y) u ∧
    Greedy L F (M.app g y) u y ∧ Inside M L.order u y

theorem construct (l : L.Valid) (sg : Segment M L.X L.order L.z L.o I) :
    ∃ J F f g, Section L I J F f g := by
  obtain ⟨J,j'⟩ := M.cartesian M.omega L.order
  obtain ⟨F,k⟩ := table l
  have s : Setup L J F := ⟨l,k,j'⟩
  let params := push M.omega (push M.empty (push J (push L.z (push L.o (push F (M.env L.order))))))
  obtain ⟨R,r'⟩ := M.relate (M.power M.omega) I params (fun t =>
    ∃ u, Walk M (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 0) u ∧
      Inside M (t 8) u (t 1)) (by
        unfold Inside
        repeat first | apply dWalk | apply def_pairAt | apply D.equal | apply D.atPair |
          apply D.both | apply D.either | apply D.some | apply D.every | apply D.imp)
  change M.Rel (M.power M.omega) I R (fun x y => ∃ u, Path L J F x u ∧ Inside M L.order u y) at r'
  obtain ⟨f,m,v'⟩ := select r' fun x hx => by
    obtain ⟨u,w⟩ := prescribed s hx
    obtain ⟨y,yy,z⟩ := point s w
    exact ⟨y,(sg _).mpr ⟨yy.1,z _ _ _ w.2.1⟩,u,w,z⟩
  obtain ⟨Q,q'⟩ := M.relate I (M.power M.omega) params (fun t =>
    ∃ u, Walk M (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 1) u ∧
      (∀ i a b c, PairAt M u i a b → Center M (t 7) a b c →
        (M.mem i (t 1) ↔ ¬ M.atPair (t 8) (t 0) c)) ∧
      Inside M (t 8) u (t 0)) (by
        unfold Inside Center
        repeat first | apply dWalk | apply def_pairAt | apply D.equal | apply D.atPair |
          apply D.both | apply D.either | apply D.some | apply D.every | apply D.neg |
          apply D.iff | apply D.imp | apply D.orderedEq | apply D.atom)
  change M.Rel I (M.power M.omega) Q (fun y x => ∃ u, Path L J F x u ∧
    Greedy L F x u y ∧ Inside M L.order u y) at q'
  obtain ⟨g,n,h⟩ := select q' fun y hy => by
    obtain ⟨x,u,hx,e,z⟩ := greedy s sg hy
    exact ⟨x,hx,u,e,z⟩
  refine ⟨J,F,f,g,⟨s,sg,m,v'⟩,n,?_,h⟩
  intro y hy
  obtain ⟨u,w,a⟩ := v' _ (n.2 _ hy).1
  obtain ⟨v,z,_,b⟩ := h _ hy
  exact single s w z a b

theorem continuous (e : Expansion L I J F f) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (ct : ∀ U, M.mem U T ↔ CantorOpen M U) :
    Cont M (M.power M.omega) T I r f := by
  have s := e.setup
  have l := s.valid
  refine ⟨e.map,?_⟩
  intro V hv
  obtain ⟨W,hw,vw⟩ := (sp _).mp hv
  obtain ⟨U,p'⟩ := pre_set e.map V
  refine ⟨U,(ct _).mpr ⟨fun _ m => ((p' _).mp m).1,?_⟩,p'⟩
  intro x hx
  obtain ⟨m,n⟩ := (p' _).mp hx
  obtain ⟨a,b,_,_,a',b',d⟩ := ((top _).mp hw).2 _ ((vw _).mp n).2
  obtain ⟨u,w,h⟩ := e.value _ m
  obtain ⟨_,_,_,_,lo,hi⟩ := location s w h
  obtain ⟨_,_,_,p₁,m₁⟩ := lo _ a'
  obtain ⟨_,_,_,p₂,m₂⟩ := hi _ b'
  obtain ⟨i,c,d',p₃,g₁,g₂⟩ := together s w p₁ p₂
  have hi' := (info s w p₃).1
  refine ⟨_,hi',?_⟩
  intro y hy z
  obtain ⟨v,w',n'⟩ := e.value _ hy
  obtain ⟨u',v'⟩ := n' _ _ _ (match_row s w w' _ hi' z _ _ p₃)
  have my := (e.map.2 _ hy).1
  exact (p' _).mpr ⟨hy,(vw _).mpr ⟨my,d _ ((e.segment _).mp my).1
    (strict_weak l m₁ (upto l g₁ u')) (weak_strict l (upto l v' g₂) m₂)⟩⟩

end IU13B.ModelBT.Line.Dyad
