import IU13BEmbEval

/-! The graph of all certified evaluations on a transitive domain
is itself a partial certificate. Use Replacement only on the definable
subdomain where existence is already known. -/
namespace IU13B1.Large.Emb.Eval
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L F D W a b x y p : M.obj}

def Graph (M : ZFCModel.{u}) (D L F : M.obj) :=
  ∀ a x, M.atPair F a x ↔ M.mem a D ∧ Value M L a x

theorem range_of_values (M : ZFCModel.{u}) (D L : M.obj) :
    ∃ W, ∀ y, M.mem y W ↔ ∃ a, M.mem a D ∧ Value M L a y := by
  obtain ⟨A,d⟩ := M.cut D (M.env L) _ (dSome M 1 0)
  change ∀ a, M.mem a A ↔ M.mem a D ∧ ∃ y, Value M L a y at d
  obtain ⟨φ,h⟩ := dValue M 2 1 0
  have e (a x : M.obj) : φ.holds M.mem (push x (push a (M.env L))) ↔ Value M L a x :=
    h (push x (push a (M.env L)))
  obtain ⟨W,u⟩ := M.laws.replacement φ (M.env L) A (fun a ha => by
    obtain ⟨x,hx⟩ := ((d a).mp ha).2
    exact ⟨x,(e a x).mpr hx,fun y hy => ((e a y).mp hy).unique hx⟩)
  refine ⟨_,fun y => (u y).trans (exists_congr fun a => ?_)⟩
  rw [e,d]
  exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,y,k.2⟩,k.2⟩⟩

theorem graph (M : ZFCModel.{u}) (D L : M.obj) :
    ∃ F W, M.Rel D W F (Value M L) ∧ Graph M D L F ∧
      ∀ y, M.mem y W ↔ ∃ a, M.mem a D ∧ Value M L a y := by
  obtain ⟨W,d⟩ := range_of_values M D L
  obtain ⟨F,f⟩ := M.relate D W (M.env L)
    (fun s => Value M (s 2) (s 0) (s 1)) (dValue M 5 0 1)
  change M.Rel D W F (Value M L) at f
  refine ⟨F,W,f,fun a x => ?_,d⟩
  constructor
  · intro k
    obtain ⟨b,y,hb,hy,m⟩ := f.1 _ k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) m
    exact ⟨hb,(f.2 _ _ hb hy).mp k⟩
  · rintro ⟨ha,v⟩
    exact (f.2 _ _ ha ((d _).mpr ⟨_,ha,v⟩)).mpr v

theorem Graph.partial_graph (r : Graph M D L F) (t : M.isTrans D) : Partial M L F := by
  intro a x k
  obtain ⟨ha,v⟩ := (r _ _).mp k
  constructor
  · intro b l
    obtain ⟨y,w,m⟩ := v.children.1 _ l
    exact ⟨_,(r _ _).mpr ⟨l.inside t ha,w⟩,m⟩
  · intro y m
    obtain ⟨b,l,w⟩ := v.children.2 _ m
    exact ⟨b,l,(r _ _).mpr ⟨l.inside t ha,w⟩⟩

theorem install (h : Partial M L F)
    (v : ∀ b, Child M L a b → ∃ y, M.atPair F b y ∧ M.mem y x)
    (w : ∀ y, M.mem y x → ∃ b, Child M L a b ∧ M.atPair F b y) :
    Value M L a x := by
  let K := M.adjoin F (M.ordered a x)
  have old (b y) (m : M.atPair F b y) : M.atPair K b y :=
    (M.adjoin_iff _ _ _).mpr (.inl m)
  refine ⟨K,?_,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro c z e
  have clauses :
      (∀ b, Child M L c b → ∃ y, M.atPair F b y ∧ M.mem y z) ∧
      (∀ y, M.mem y z → ∃ b, Child M L c b ∧ M.atPair F b y) := by
    rcases (M.adjoin_iff _ _ _).mp e with q|q
    · exact h c z q
    · obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q
      exact ⟨v,w⟩
  constructor
  · intro b l
    obtain ⟨y,u,m⟩ := clauses.1 _ l
    exact ⟨_,old _ _ u,m⟩
  · intro y m
    obtain ⟨b,l,u⟩ := clauses.2 _ m
    exact ⟨b,l,old _ _ u⟩

theorem parent (r : Graph M D L F) (t : M.isTrans D) (ha : M.mem a D)
    (ready : ∀ b, Child M L a b → ∃ y, Value M L b y) : ∃ x, Value M L a x := by
  obtain ⟨x,hx⟩ := M.cut (M.sUnion (M.sUnion F)) (push L (push a (M.env F)))
    (fun s => ∃ b, Child M (s 1) (s 2) b ∧ M.atPair (s 3) b (s 0))
    (by unfold Child; int16410)
  change ∀ y, M.mem y x ↔ M.mem y (M.sUnion (M.sUnion F)) ∧
    ∃ b, Child M L a b ∧ M.atPair F b y at hx
  refine ⟨x,install (r.partial_graph t) (fun b h => ?_) (fun y m => ((hx _).mp m).2)⟩
  obtain ⟨y,v⟩ := ready b h
  have k := (r _ _).mpr ⟨h.inside t ha,v⟩
  exact ⟨y,k,(hx y).mpr ⟨second k,b,h,k⟩⟩

end IU13B1.Large.Emb.Eval
