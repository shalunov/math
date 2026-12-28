import TreeFinite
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

open Fragment

def Portion (V : ZFCModel.{0}) (U A X : V.obj) :=
  ∀ i, V.mem i X ↔ V.mem i U ∧ V.mem i A

theorem portion (V : ZFCModel.{0}) (U A : V.obj) : ∃ X, Portion V U A X := by
  obtain ⟨X,h⟩ := V.cut U (V.env A) (fun s => V.mem (s 0) (s 1)) (by int16410)
  exact ⟨X,h⟩

structure Window (V : ZFCModel.{0}) (U X : V.obj) : Prop where
  basis : Basis V U
  reals : Portion V U (C V) X

namespace Window
variable (h : Window V U X)
include h

theorem map (m : V.mem f U) : V.Map f A X ↔ V.Map f A (C V) := by
  have t := h.basis.transitive
  exact ⟨fun g => ⟨g.1,fun i a => ⟨((h.reals _).mp (g.2 i a).1).2,(g.2 i a).2⟩⟩,
    fun g => ⟨g.1,fun i a => ⟨(h.reals _).mpr ⟨(components t (t _ m _ (g.2 i a).2)).2,
      (g.2 i a).1⟩,(g.2 i a).2⟩⟩⟩

theorem output (b : V.mem s U) :
    Out V V.omega X s i x v ↔ Out V V.omega (C V) s i x v := by
  constructor
  · rintro ⟨e,k,m,y,n,r⟩
    exact ⟨((h.reals _).mp e).2,_,m,_,((h.reals _).mp n).2,r⟩
  rintro ⟨e,k,m,y,n,r,p⟩
  have t := h.basis.transitive
  obtain ⟨d,c⟩ := components t (components t (components t (t _ b _ r)).2).2
  exact ⟨(h.reals _).mpr ⟨c,e⟩,_,m,_,(h.reals _).mpr ⟨d,n⟩,r,p⟩

theorem active (b : V.mem s U) :
    Active V V.omega X s i x ↔ Active V V.omega (C V) s i x := by
  constructor
  · exact fun ⟨_,_,e⟩ => ⟨_,((h.output b).mp e).1,(h.output b).mp e⟩
  exact fun ⟨_,_,e⟩ => ⟨_,((h.output b).mpr e).1,(h.output b).mpr e⟩

theorem tests (b : V.mem s U) (c : V.mem t U) :
    Tests V V.omega X s t x y ↔ Tests V V.omega (C V) s t x y := by
  constructor
  · intro g i m r v _ e
    have a := (h.output b).mpr e
    exact g _ m (mt (h.active c).mp r) _ a.1 a
  intro g i m r v _ e
  have a := (h.output b).mp e
  exact g _ m (mt (h.active c).mpr r) _ a.1 a

theorem compare (b : V.mem s U) (c : V.mem t U) (m : V.mem a U) :
    Compare V V.omega X a s J t K ↔ Compare V V.omega (C V) a s J t K := by
  constructor
  · rintro ⟨p,q,g⟩
    refine ⟨p,q,?_⟩
    intro x e
    obtain ⟨y,r,l,n⟩ := g x e
    exact ⟨_,((h.reals _).mp r).2,l,(h.tests b c).mp n⟩
  rintro ⟨p,q,g⟩
  refine ⟨p,q,?_⟩
  intro x e
  obtain ⟨y,r,l,n⟩ := g x e
  have z := h.basis.transitive
  exact ⟨_,(h.reals _).mpr ⟨(components z (z _ m _ l)).2,r⟩,l,(h.tests b c).mpr n⟩

theorem defeat (q : Portion V U W.Q Q) (ma : V.mem a U) (d : V.mem B₀ U)
    (e : V.mem s U) (j : V.mem J U) (l : V.mem L U) :
    Defeat V V.omega X Q a B₀ s J L ↔ Defeat V V.omega (C V) W.Q a B₀ s J L := by
  unfold Defeat
  rw [h.map l]
  apply and_congr
  · exact ⟨fun ⟨_,y,p⟩ => ⟨_,((q _).mp y).2,p⟩,by
      rintro ⟨_,y,rfl⟩
      exact ⟨_,(q _).mpr ⟨h.basis.ordered e j,y⟩,rfl⟩⟩
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun t => forall_congr' fun K => forall_congr' fun p =>
    forall_congr' fun r => forall_congr' fun g => ?_
  have z := h.basis.transitive
  have w := (components z (z _ d _ (g ▸ r : V.mem (V.ordered t K) B₀))).1
  rw [h.compare e w ma,h.compare w e l]
end Window

end IU13B2.Dyadic.InternalTree
