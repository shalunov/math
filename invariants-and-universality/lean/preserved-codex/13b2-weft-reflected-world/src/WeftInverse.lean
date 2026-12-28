import WeftGiven
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

theorem iso_inverse (e : Inclusion V E) (t : Function.Surjective e.j) :
    ∃ r : Inclusion E V, (∀ x, r.j (e.j x) = x) ∧ (∀ x, e.j (r.j x) = x) := by
  let f := fun y => (t y).choose
  have b (y) : e.j (f y) = y := (t y).choose_spec
  have a (x) : f (e.j x) = x := e.inj _ _ (b _)
  have inj (x y) (l : f x = f y) : x = y := by rw [←b x,←b y,l]
  have mem (x y) : V.mem y (f x) ↔ ∃ z, E.mem z x ∧ f z = y := by
    rw [←e.mem,b]
    exact ⟨fun h => ⟨_,h,a _⟩,fun ⟨z,h,q⟩ => by rwa [←q,b]⟩
  exact ⟨⟨f,inj,mem⟩,a,b⟩

theorem iso_map (e : Inclusion V E) (t : Function.Surjective e.j) (f A B : V.obj) :
    E.Map (e.j f) (e.j A) (e.j B) ↔ V.Map f A B := by
  refine ⟨?_,lift_map e⟩
  intro u
  obtain ⟨r,a,_⟩ := iso_inverse e t
  simpa only [a] using lift_map r u

theorem iso_power (e : Inclusion V E) (t : Function.Surjective e.j) (x : V.obj) :
    e.j (V.power x) = E.power (e.j x) := by
  apply E.laws.ext
  intro z
  obtain ⟨y,rfl⟩ := t z
  rw [e.mem,V.laws.power_spec,E.laws.power_spec,transferSub]

theorem iso_equinum (e : Inclusion V E) (m : V.Equinum A B) :
    E.Equinum (e.j A) (e.j B) := by
  obtain ⟨f,l,i,o⟩ := m
  refine ⟨_,lift_map e l,lift_inj e l i,?_⟩
  intro y h
  obtain ⟨y,k,rfl⟩ := (e.members _ _).mp h
  obtain ⟨x,u,v⟩ := o y k
  exact ⟨_,(e.mem _ _).mpr u,(lift_app e l u).trans (congrArg e.j v)⟩

theorem iso_card (e : Inclusion V E) (t : Function.Surjective e.j) (m : V.Card A) :
    E.Card (e.j A) := by
  refine ⟨ordinal_up e m.1,?_⟩
  intro x u k
  obtain ⟨r,a,_⟩ := iso_inverse e t
  obtain ⟨x,x₀,rfl⟩ := (e.members _ _).mp u
  exact m.2 _ x₀ (by simpa only [a] using iso_equinum r k)

end IU13B2.Dyadic.InternalTree.Loom
