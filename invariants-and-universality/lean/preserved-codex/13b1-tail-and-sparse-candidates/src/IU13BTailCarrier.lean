import IU13BRunObstruction

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable {W : ZFCModel.{0}} (e : Inclusion V W) {F₀ X₀ : W.obj}

def Carrier (P a : V.obj) (G : Set V.obj) (X₀ : W.obj) :=
  ∀ x, W.mem x X₀ ↔ ∃ p, Viable V P a G p ∧ e.j p = x

theorem quotient_set (P Q a : V.obj) (v : Visible e F₀ G) (sub : ∀ p ∈ G, V.mem p Q) :
    ∃ X, Carrier e P a G X := by
  obtain ⟨U,m⟩ := V.relate P Q (V.env a)
    (fun s => Bank13B2.Prefix V (s 0) (s 2) (s 1)) (by unfold Bank13B2.Prefix; int16410)
  change V.Rel P Q U (fun x y => Bank13B2.Prefix V x a y) at m
  obtain ⟨X,k⟩ := W.cut (e.j P) (push F₀ (W.env (e.j U)))
    (fun s => ∃ q, W.mem q (s 1) ∧ W.atPair (s 2) (s 0) q) (by int16410)
  refine ⟨X,?_⟩
  intro x
  apply (k _).trans
  constructor
  · rintro ⟨mp,q,l,b⟩
    obtain ⟨p,h,rfl⟩ := (e.members _ _).mp mp
    obtain ⟨q,t,rfl⟩ := (v _).mp l
    exact ⟨p,⟨h,q,t,(m.2 _ _ h (sub q t)).mp ((e.graph _ _ _).mp b)⟩,rfl⟩
  rintro ⟨p,⟨k,q,t,b⟩,rfl⟩
  exact ⟨(e.mem _ _).mpr k,_,(v _).mpr ⟨q,t,rfl⟩,(e.graph _ _ _).mpr ((m.2 _ _ k (sub q t)).mpr b)⟩

theorem tail_order (o : OrderOn V P L) (w : Carrier e P a G X₀) : OrderOn W X₀ (e.j L) := by
  constructor
  · intro x i
    obtain ⟨p,h,rfl⟩ := (w x).mp i
    exact (e.graph _ _ _).mpr (o.refl _ h.1)
  intro x y z h k l
  obtain ⟨x,t,rfl⟩ := (w _).mp h
  obtain ⟨y,u,rfl⟩ := (w _).mp k
  obtain ⟨z,v,rfl⟩ := (w _).mp l
  rw [e.graph,e.graph,e.graph]
  exact o.transitive _ _ _ t.1 u.1 v.1

end IU13B1.Tail
