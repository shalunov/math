import WeftReinterpret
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

def captured (g : Generic (first V) G) (A : V.obj) (e : Inclusion V E)
    (ι : Inclusion (Ext g) E) (v Z : E.obj) :=
  ∃ X Y K U F i π z, Circuit V X Y U F ∧ V.mem i X ∧ Grid V π ∧
    (∀ x, E.mem x (C E) → (E.mem x Z ↔ pairedTest E (e.j X) (e.j Y) (e.j K) (e.j π) (e.j i) x z)) ∧
    ∃ D f n m, constraints V D ∧ V.Map f (C V) D ∧ compiled V X Y K π i f ∧
      signBank g A D f n m ∧ bothSigns E (ι.j n) (ι.j m) z E.omega ∧
      (∀ t, bothSigns E (ι.j n) (ι.j m) t E.omega ↔ jointPoint V A X Y K π i e v t) ∧
      ∀ {W₀ : ZFCModel.{0}} (a : Inclusion V W₀) (b : Inclusion (Ext g) W₀),
        (∀ j, b.j (ck g j) = a.j j) → ∀ t, bothSigns W₀ (b.j n) (b.j m) t W₀.omega ↔
          W₀.mem t (C W₀) ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) →
            (Ext g).atPair (Dyadic.F g) (ck g x) (ck g y) →
              (V.atPair A x y ↔ testPoint W₀ (a.j (V.app f x)) t)

theorem capture (g : Generic (first V) G) (e : Inclusion V E) (ι : Inclusion (Ext g) E)
    (w : ∀ j, ι.j (ck g j) = e.j j) (o : e.j V.omegaOne = E.omegaOne)
    {r v H Z : E.obj} (l : RealizedSeries E (ι.j (Dyadic.F g)) r v H)
    (t : OldTrace e A v Z) : captured g A e ι v Z := by
  obtain ⟨X,Y,K,U,F,i,π,z,c,p,d,y,u⟩ := old_trace_point e o t
  obtain ⟨D,f,k,b,j⟩ := compile_joint c p K π
  obtain ⟨n,m,h⟩ := sign_bank g k A f
  have v₀ (a) := (reinterpret g b h e ι w l a).trans (joint_iff c p d j e A v a).symm
  exact ⟨X,Y,K,U,F,i,π,z,c,p,d,u,D,f,n,m,k,b,j,h,(v₀ z).mpr y,v₀,
    fun {_} a b' w' t' => assignment_law g b h a b' w' t'⟩

end IU13B2.Dyadic.InternalTree.Loom
