import B2InsidePinned
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

variable {I J P₀ : V.obj → Prop} {b₀ : Prop}

theorem projectedInside.early {p : V.obj → V.obj → Prop} (r : projectedInside V I π Q p)
    (w : carriesGames V I Q H) (m : readsStock V J Q H) (e : classElementary V.mem J I) :
    projectedInside V J π Q p := by
  obtain ⟨B,W,d,a,_,_,q⟩ := r
  have u := m.matrices W (fun i t => (w.matrices _).mpr (a.1 i t))
  refine ⟨B,W,d,a,m.subsets _ d.1,u,?_⟩
  intro x y l k
  exact (q x y l k).trans (e.2 _ (inner_push (inner_push (inner_push
    (w := V.env W) (fun _ => u) m.cantor) (m.reals _ k)) (m.reals _ l)) readProjection).symm

theorem payoffInput.early (r : payoffInput V I Q π A f k R b₀)
    (w : carriesGames V I Q H) (m : readsStock V J Q H) (e : classElementary V.mem J I) :
    payoffInput V J Q π A f k R b₀ :=
  ⟨r.1,m.games _ (fun t b => (w.realPairs _).mpr (r.1.1 t b)),r.2.2.1,fun τ d =>
    ⟨(r.2.2.2 τ d).1.early w m e,(r.2.2.2 τ d).2.early w m e⟩⟩

theorem readsStock.strategy (m : readsStock V J Q H) (p : V.Product (C V) (C V) Q)
    (l : V.Map f (C V) (C V)) : J f := by
  apply m.games
  intro t e
  obtain ⟨x,d,rfl⟩ := l.1 _ e
  exact (p _).mpr ⟨_,_,d,(l.2 x d).1,rfl⟩

theorem readsStock.won (m : readsStock V J Q H) (p : V.Product (C V) (C V) Q) (R : V.obj) :
    IU13B2.Dyadic.InternalTree.Loom.won V R ↔
      (∃ s, J s ∧ leadPlay V s ∧ ∀ y, J y → V.mem y (C V) → V.atPair R (V.app s y) y) ∨
      ∃ s, J s ∧ replyPlay V s ∧ ∀ x, J x → V.mem x (C V) → ¬V.atPair R x (V.app s x) := by
  constructor
  · rintro (⟨s,t,z⟩|⟨s,t,z⟩)
    · exact .inl ⟨s,m.strategy p t.1,t,fun _ _ a => z _ a⟩
    exact .inr ⟨s,m.strategy p t.1,t,fun _ _ a => z _ a⟩
  rintro (⟨s,_,t,z⟩|⟨s,_,t,z⟩)
  · exact .inl ⟨s,t,fun _ a => z _ (m.reals _ a) a⟩
  exact .inr ⟨s,t,fun _ a => z _ (m.reals _ a) a⟩

end IU13B2.Dyadic.InternalTree.Loom
