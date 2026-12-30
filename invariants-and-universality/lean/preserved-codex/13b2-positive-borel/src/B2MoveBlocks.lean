import B2MovePayoffs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open IU16410.ZFCModel.Bank13B2
variable {J : V.obj → Prop} {i l r U L H F D : V.obj}

def longBlocks (V : ZFCModel.{0}) (J : V.obj → Prop) :=
  ∀ d k, V.Ordinal d → V.Ordinal k → ∃ F X, V.Map F d X ∧
    (∀ i, V.mem i d → J (V.app F i) ∧ V.mem k (V.app F i)) ∧
    ∀ i j, V.mem i d → V.mem j d → V.mem i j → V.mem (V.app F i) (V.app F j)

def checkedTail (M : Presentation O) (g : Generic O S) (J : V.obj → Prop)
    (k : V.obj) (x : (extension M g).obj) :=
  ∃ i, J i ∧ V.mem k i ∧ check M g i = x

theorem check_block {E : ZFCModel.{0}} (e : Inclusion V E) (m : V.Map F D X) :
    E.Map (e.j F) (e.j D) (e.j X) ∧
      ∀ i, V.mem i D → E.app (e.j F) (e.j i) = e.j (V.app F i) := by
  have app (i) (a : V.mem i D) : E.app (e.j F) (e.j i) = e.j (V.app F i) := by
    apply E.laws.application _ _ _ ((e.graph _ _ _).mpr (m.2 _ a).2)
    intro z p
    obtain ⟨x,y,c,d,rfl⟩ := port_pair e p
    obtain rfl := e.inj _ _ d
    exact congrArg e.j (map_at m c).symm
  refine ⟨⟨?_,?_⟩,app⟩
  · intro t b
    obtain ⟨w,d,rfl⟩ := (e.members _ _).mp b
    obtain ⟨i,u,rfl⟩ := m.1 _ d
    exact ⟨_,(e.mem _ _).mpr u,by rw [e.ordered,app i u]⟩
  intro x a
  obtain ⟨i,u,rfl⟩ := (e.members _ _).mp a
  rw [app i u]
  exact ⟨(e.mem _ _).mpr (m.2 _ u).1,(e.graph _ _ _).mpr (m.2 _ u).2⟩

theorem move_bound (a : V.Ordinal x) (b : V.Ordinal y) :
    ∃ z, V.Ordinal z ∧ ∀ i, V.Ordinal i → V.mem z i → V.mem x i ∧ V.mem y i := by
  rcases ord_compare a b with s|t
  · exact ⟨x,a,fun i o e => ⟨e,by
      rcases sharp_ordinal_trichotomy a b with rfl|p|p
      · exact e
      · exact (not_self (s _ p)).elim
      exact o.1 _ e _ p⟩⟩
  exact ⟨y,b,fun _ o e => ⟨o.1 _ e _ t,e⟩⟩

theorem longBlocks.move (b : longBlocks V J) (ord : ∀ i, J i → V.Ordinal i)
    (ok : V.Ordinal k) (M : Presentation O) (g : Generic O S) :
    longBlocks (extension M g) (checkedTail M g J k) := by
  let e := checkInclusion M g
  intro d h od oh
  obtain ⟨a,oa,rfl⟩ := sharp_original_no_new_ordinals M g d od
  obtain ⟨y,oy,rfl⟩ := sharp_original_no_new_ordinals M g h oh
  obtain ⟨z,oz,w⟩ := move_bound ok oy
  obtain ⟨F,X,m,t,u⟩ := b a z oa oz
  obtain ⟨n,r⟩ := check_block e m
  refine ⟨_,_,n,?_,?_⟩
  · intro i x
    obtain ⟨j,v,rfl⟩ := (e.members a _).mp x
    obtain ⟨c,l⟩ := t j v
    obtain ⟨p,q⟩ := w _ (ord _ c) l
    exact ⟨⟨_,c,p,(r j v).symm⟩,by rw [r j v]; exact (e.mem _ _).mpr q⟩
  intro i j x y h
  obtain ⟨i,s,rfl⟩ := (e.members a _).mp x
  obtain ⟨j,t,rfl⟩ := (e.members a _).mp y
  rw [r _ s,r _ t]
  exact (e.mem _ _).mpr (u _ _ s t ((e.mem _ _).mp h))

end IU13B2.Dyadic.InternalTree.Loom
