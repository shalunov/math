import B2IntervalPull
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

theorem pairOfActualMaps (m : V.Map f (C V) X) (n : V.Map k (C V) X)
    (u : V.Product X X U) :
    ∃ w, V.Map w (C V) U ∧ ∀ t, V.mem t (C V) →
      V.app w t = V.ordered (V.app f t) (V.app k t) := by
  obtain ⟨_,r⟩ := V.relate (C V) U (push f (V.env k))
    (fun s => ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) (s 0) y ∧
      s 1 = V.ordered x y) (by int16410)
  change V.Rel (C V) U _ (fun t z => ∃ x y, V.atPair f t x ∧ V.atPair k t y ∧
    z = V.ordered x y) at r
  obtain ⟨w,p,q⟩ := select r (fun _ i => ⟨_,(product_entry u _ _).mpr
    ⟨(m.2 _ i).1,(n.2 _ i).1⟩,_,_,(m.2 _ i).2,(n.2 _ i).2,rfl⟩)
  refine ⟨_,p,?_⟩
  intro t i
  obtain ⟨_,_,a,d,e⟩ := q t i
  rw [map_at m a,map_at n d]; exact e

theorem lineModel.pullPlane (h : lineModel V X b Y) (u : V.Product Y Y H)
    (m : ContinuousBits V f) (n : ContinuousBits V k)
    (z : borelOn V H (orderPlaneOpen V Y H) A) :
    Event V (fun t => V.atPair A (V.app b (V.app f t)) (V.app b (V.app k t))) := by
  obtain ⟨_,l,q⟩ := joinMaps m.1 h.1.map
  obtain ⟨_,r,s⟩ := joinMaps n.1 h.1.map
  obtain ⟨U,j⟩ := V.cartesian X X
  obtain ⟨w,p,e⟩ := pairOfActualMaps l r j
  have rule (t) (i : V.mem t (C V)) :
      V.app w t = V.ordered (V.app b (V.app f t)) (V.app b (V.app k t)) := by
    rw [e _ i,q _ i,s _ i]
  have sub : V.sub H U := by
    intro a v
    obtain ⟨_,_,i,d,rfl⟩ := (u _).mp v
    exact (product_entry j _ _).mpr ⟨h.sub _ i,h.sub _ d⟩
  have all := (h.plane_opens u).mp (line_rectangle u u h.open_all h.open_all)
  have loc (O) (o : orderPlaneOpen V Y H O) : localOpen V (fun x => V.mem (V.app w x) O) := by
    intro x i d
    rw [rule _ i] at d
    obtain ⟨j,a,c⟩ := (h.plane_open u o).2 _ _ (m.1.2 _ i).1 (n.1.2 _ i).1 d
    obtain ⟨_,e,l⟩ := localWords.continuous m _ i _ a
    obtain ⟨_,v,r⟩ := localWords.continuous n _ i _ a
    obtain ⟨_,k,t,z⟩ := InternalTree.larger e v
    refine ⟨_,k,?_⟩
    intro y b₀ g₀
    rw [rule _ b₀]
    exact c _ _ (m.1.2 _ b₀).1 (n.1.2 _ b₀).1
      (l _ b₀ (InternalTree.shrink g₀ t)) (r _ b₀ (InternalTree.shrink g₀ z))
  exact (eventOnSubspace p sub all (fun _ o => ⟨o.1,loc _ o⟩) z).agree
    (fun _ i => by rw [rule _ i]; rfl)

end IU13B2.Dyadic.InternalTree.Loom
