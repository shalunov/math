import B2UnitMass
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

theorem diracMass.graph (h : lineModel V X b Y) (m : V.Map f Y Y) :
    ∃ K D, V.Product Y (V.power Y) D ∧ V.Map K D X ∧ diracMass V Y f K := by
  obtain ⟨D,d⟩ := V.cartesian Y (V.power Y)
  let value (p z : V.obj) :=
    ∃ x B y, p = V.ordered x B ∧ V.atPair f x y ∧
      (V.mem y B → z = V.omega) ∧ (¬ V.mem y B → z = V.empty)
  obtain ⟨_,r⟩ := V.relate D X (push f (push V.omega (V.env V.empty)))
    (fun s => ∃ x B y, s 0 = V.ordered x B ∧ V.atPair (s 2) x y ∧
      (V.mem y B → s 1 = s 3) ∧ (¬V.mem y B → s 1 = s 4)) (by int16410)
  change V.Rel D X _ value at r
  obtain ⟨K,n,l⟩ := select r (fun t i => by
    obtain ⟨x,B,a,_,rfl⟩ := (d _).mp i
    by_cases e : V.mem (V.app f x) B
    · exact ⟨_,h.1.endpoints.2,_,_,_,rfl,(m.2 _ a).2,fun _ => rfl,fun j => (j e).elim⟩
    exact ⟨_,h.1.endpoints.1,_,_,_,rfl,(m.2 _ a).2,fun j => (e j).elim,fun _ => rfl⟩)
  refine ⟨_,_,d,n,?_⟩
  intro x B i j
  obtain ⟨a,c,y,t,o,z⟩ := l _ ((product_entry d x B).mpr ⟨i,(V.laws.power_spec _ _).mpr j⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj t
  rw [map_at m o]
  exact z

def seenBefore (V : ZFCModel.{0}) (F y i : V.obj) :=
  ∃ j A, V.mem j i ∧ V.atPair F j A ∧ V.mem y A

theorem firstHitGraph (h : binaryInterval V X b) (F y : V.obj) :
    ∃ p, V.Map p V.omega X ∧ ∀ i, V.mem i V.omega →
      (seenBefore V F y i → V.app p i = V.omega) ∧
      (¬seenBefore V F y i → V.app p i = V.empty) := by
  obtain ⟨_,r⟩ := V.relate V.omega X (push F (push y (push V.omega (V.env V.empty))))
    (fun s => (seenBefore V (s 2) (s 3) (s 0) → s 1 = s 4) ∧
       (¬seenBefore V (s 2) (s 3) (s 0) → s 1 = s 5)) (by unfold seenBefore; int16410)
  exact select r (fun i _ => by
    by_cases e : seenBefore V F y i
    · exact ⟨_,h.endpoints.2,fun _ => rfl,fun j => (j e).elim⟩
    exact ⟨_,h.endpoints.1,fun j => (e j).elim,fun _ => rfl⟩)

end IU13B2.Dyadic.InternalTree.Loom
