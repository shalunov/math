import TreeFiniteFilter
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

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

namespace Atomic
variable (h : Atomic W H A U f p F g forms)
include h

theorem hit {P₀ : V.obj → V.obj → Prop}
    (e : Read.Evaluation V U F R v) (r : CheckOps V H A)
    (m : V.mem N A) (n : V.mem X A) (w : Hit V X N P₀) (z : V.obj) :
    V.mem z (V.app v (V.app f N)) ↔
      ∃ x, V.mem x A ∧ V.mem x X ∧ V.app f x = z ∧ ∃ a, V.mem a F ∧ P₀ x a := by
  have d := h.hull.ready.candidate.slice
  rw [h.rule e m]
  constructor
  · rintro ⟨u,b,⟨t,p,k⟩,rfl⟩
    obtain ⟨c,x,j,y,g⟩ := w.1 _ _ k
    obtain ⟨x',a,l,i⟩ := r.2 _ _ n b ⟨_,d.trans _ (d.d.hull.inside _ n) _ j,j,y⟩
    obtain rfl := IU11121.Extension.reflect (pres V) c y i (agree (pres V) c y y)
    exact ⟨_,a,l,h.checked e r a b i,_,p,g⟩
  rintro ⟨x,b,i,rfl,t,p,k⟩
  obtain ⟨a,j⟩ := h.old p
  obtain ⟨_,u,q⟩ := w.2.1 _ _ i j k
  have c := Read.stays d.trans (d.d.hull.inside _ m) (F := F) ⟨_,p,q⟩
  obtain ⟨_,l,o,g⟩ := r.1 d.d.hull.pairs _ _ _ m b a ⟨_,c,u,q⟩
  exact ⟨_,l,⟨_,p,g⟩,(h.checked e r b l o).symm⟩

theorem edge_value (e : Read.Evaluation V U F R v) (r : CheckOps V H A)
    (m : V.mem N A) (n : V.mem X A) (w : V.Product W.Q W.Q X)
    (name : EdgeName W N) :
    Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) (V.app v (V.app f N)) := by
  obtain ⟨Y,t,i⟩ := name
  obtain rfl := V.laws.ext X Y fun j => (w _).trans (t _).symm
  have d := h.hull.ready.candidate
  have c := d.slice.d
  have k (x) := c.stock (x := x) W d.second
  have eq {x y} (l : V.mem (V.ordered x y) A) (b : V.mem x W.Q) (j : V.mem y W.Q) :
      V.app f (V.ordered x y) = V.ordered x y := by
    rw [c.ordered l,c.second (W := W) b (c.unpack l).1,c.second (W := W) j (c.unpack l).2]
  have row (z) : V.mem z (V.app v (V.app f N)) ↔
      ∃ x y, V.mem x (V.app f W.Q) ∧ V.mem y (V.app f W.Q) ∧ z = V.ordered x y ∧
        ∃ a, V.mem a F ∧ Edge V V.omega (C V) a z := by
    rw [h.hit e r m n i]
    constructor
    · rintro ⟨_,l,j,rfl,t,p,b⟩
      obtain ⟨_,_,x,y,rfl⟩ := (w _).mp j
      rw [eq l x y]
      exact ⟨_,_,(k _).mpr ⟨x,(c.unpack l).1⟩,(k _).mpr ⟨y,(c.unpack l).2⟩,rfl,t,p,b⟩
    rintro ⟨_,_,l,j,rfl,b⟩
    obtain ⟨x,u⟩ := (k _).mp l
    obtain ⟨y,v⟩ := (k _).mp j
    have a := c.hull.pairs _ _ u v
    exact ⟨_,a,(w _).mpr ⟨_,_,x,y,rfl⟩,eq a x y,b⟩
  constructor
  · intro z u
    obtain ⟨_,_,x,y,p,_⟩ := (row _).mp u
    exact ⟨_,_,x,y,p⟩
  intro x y l j
  obtain ⟨s,J,_,rfl⟩ := split_stock W ((k _).mp l).1
  obtain ⟨t,K,_,rfl⟩ := split_stock W ((k _).mp j).1
  refine Iff.trans ?_ ((edge_pair _ _ _ _ _ _ _ _).trans (h.order l j)).symm
  constructor
  · intro g
    obtain ⟨_,_,_,_,_,a,b,r⟩ := (row _).mp g
    exact ⟨_,b,(edge_pair _ _ _ _ _ _ _ _).mp r⟩
  rintro ⟨_,a,b⟩
  exact (row _).mpr ⟨_,_,l,j,rfl,_,a,(edge_pair _ _ _ _ _ _ _ _).mpr b⟩
end Atomic

end IU13B2.Dyadic.InternalTree
