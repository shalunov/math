import TreeLookup
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing
variable {forms : List Formula}
namespace ChosenHull
variable (h : ChosenHull W H A U f p F g forms)
include h

theorem hand (u : V.mem (V.ordered s J) (V.app f W.Q)) : V.sub J (V.app f (C V)) := by
  have c := h.ready.candidate
  obtain ⟨q,m⟩ := (c.slice.d.stock W c.second).mp u
  have t := ((W.handsets _).mp ((stock_pair W _ _).mp q).2.1)
  have l := c.slice.d.hull.elements _ (c.slice.d.unpack m).2 (Cross.finite_count t.2)
  intro x e
  exact c.slice.reals.mpr ⟨c.slice.d.real (t.1 _ e) (l _ e) ▸
    (c.slice.d.maps.1.2 _ (l _ e)).1,t.1 _ e⟩

theorem combine (w : Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) L)
    (u : V.mem (V.ordered s J) (V.app f W.Q)) (v : V.mem (V.ordered s K) (V.app f W.Q)) :
    Bank13B2.common V (V.app f W.Q) L (V.ordered s J) (V.ordered s K) := by
  have c := h.ready.candidate
  have d := c.slice.d
  obtain ⟨b,m⟩ := (d.stock W c.second).mp u
  obtain ⟨e,n⟩ := (d.stock W c.second).mp v
  have j := (stock_pair W _ _).mp b
  have k := (stock_pair W _ _).mp e
  let Y := V.sUnion (V.pair J K)
  have z : V.mem (V.ordered s Y) (V.app f W.Q) :=
    (d.stock W c.second).mpr ⟨(stock_pair W _ _).mpr
      ⟨j.1,merge_family W.handsets j.2.1 k.2.1,j.2.2⟩,d.hull.pairs _ _ (d.unpack m).1
        (h.ready.joins _ _ (d.unpack m).2 (d.unpack n).2)⟩
  have side {I} (r : V.mem (V.ordered s I) (V.app f W.Q)) (sub : V.sub I Y) :
      V.atPair L (V.ordered s Y) (V.ordered s I) := by
    refine (w.2 _ _ z r).mpr ((edge_pair _ _ _ _ _ _ _ _).mpr ⟨refl s,sub,?_⟩)
    intro x e
    have i := h.tape.2 _ (h.hand r _ e)
    exact ⟨_,i.1,i.2,fun _ _ no v d t => (no ⟨v,d,t⟩).elim⟩
  exact ⟨_,z,side u (fun _ a => (union_iff _ _ _ _).mpr (.inl a)),
    side v (fun _ a => (union_iff _ _ _ _).mpr (.inr a))⟩

theorem single (w : Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) L)
    (m : Maximal V (V.app f W.Q) L B) : Single V B := by
  rintro _ _ _ u v ⟨_,rfl⟩ ⟨_,rfl⟩
  exact m.2.1 _ _ u v (h.combine w (m.1 _ u) (m.1 _ v))

theorem broad (w : Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) L)
    (u : V.mem (V.ordered s J) (V.app f W.Q)) (v : V.mem (V.ordered t K) (V.app f W.Q))
    (e : V.atPair L (V.ordered s J) (V.ordered t K)) :
    Compare V V.omega (C V) (V.sUnion F) s J t K := by
  have c := h.ready.candidate
  have z := c.slice.d.transitive
  have r := z _ (c.slice.d.maps.1.2 _ c.second).1
  obtain ⟨a,b,p⟩ := (edge_pair _ _ _ _ _ _ _ _).mp ((w.2 _ _ u v).mp e)
  refine ⟨a,b,?_⟩
  intro x m
  obtain ⟨_,y,j,g⟩ := p _ m
  exact ⟨_,(c.slice.reals.mp y).2,j,(c.slice.tests_iff (components z (r _ u)).1
    (components z (r _ v)).1).mp g⟩
end ChosenHull

end IU13B2.Dyadic.InternalTree
