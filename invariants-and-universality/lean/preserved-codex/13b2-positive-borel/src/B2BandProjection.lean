import B2IntervalPlane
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

theorem bandClamp.firstProjection (h : lineModel V X b Y) (m : ContinuousBits V f)
    (p : bandClamp V Y b U k) (o : ∀ O, orderLineOpen V Y O → V.mem O W) :
    ∃ w, V.Map w (C V) Y ∧ splitsLocally V W w ∧
      ∀ t, V.mem t (C V) → V.mem (V.app b (V.app f t)) U →
        V.app w t = V.app b (V.app f t) := by
  obtain ⟨g,a,q⟩ := joinMaps m.1 p.map
  have loc := (localWords.continuous m).join p.localBits m.1 q
  obtain ⟨w,n,d⟩ := joinMaps a h.1.map
  have r (x) (i : V.mem x (C V)) : V.mem (V.app b (V.app g x)) Y := by
    rw [q _ i]
    exact p.into _ (m.1.2 _ i).1
  refine ⟨w,⟨n.1,fun _ i => ⟨(d _ i).symm ▸ r _ i,(n.2 _ i).2⟩⟩,?_,?_⟩
  · intro x y i j e
    rw [d _ i,d _ j] at e
    obtain ⟨A,z,u,l,v,t⟩ := h.neighborhood (a.2 _ i).1 (a.2 _ j).1 (r _ i) e
    obtain ⟨_,c,f₀⟩ := loc _ i _ l
    obtain ⟨_,e₀,g₀⟩ := loc _ j _ l
    obtain ⟨_,w₀,l₁,l₂⟩ := InternalTree.larger c e₀
    refine ⟨_,_,o _ (h.opens.mp u),w₀,?_,?_⟩
    · intro y m z
      rw [d _ m]
      exact v _ (a.2 _ m).1 (f₀ _ m (InternalTree.shrink z l₁))
    intro x m z
    rw [d _ m]
    exact t _ (a.2 _ m).1 (g₀ _ m (InternalTree.shrink z l₂))
  intro x i v
  rw [d _ i,q _ i,p.same _ (m.1.2 _ i).1 v]

end IU13B2.Dyadic.InternalTree.Loom
