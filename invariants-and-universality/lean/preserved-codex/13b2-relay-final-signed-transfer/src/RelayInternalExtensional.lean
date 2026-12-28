import RelayInternalReadback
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def readsDown (V : ZFCModel.{0}) (π r d : V.obj) :=
  ∀ i, V.mem i V.omega → ∀ x, V.mem x (V.app d i) ↔
    ∃ j, V.mem j V.omega ∧ Bit V π r j i ∧ V.atPair d j x

theorem readsDown.forward (c : readsDown V π r d) (m : V.Map d V.omega Y)
    (u : V.mem i V.omega) (v : V.mem j V.omega) (a : Bit V π r i j) :
    V.mem (V.app d i) (V.app d j) :=
  (c j v _).mpr ⟨i,u,a,(m.2 _ u).2⟩

theorem readsDown.backward (c : readsDown V π r d) (m : V.Map d V.omega Y)
    (e : congruentRows V π r) (u : V.mem i V.omega) (v : V.mem j V.omega)
    (a : V.mem (V.app d i) (V.app d j)) : Bit V π r i j := by
  obtain ⟨D,h⟩ := V.cut Y (push V.omega (push d (push π (V.env r))))
    (fun s => ∃ i j y, V.mem i (s 1) ∧ V.mem j (s 1) ∧ V.atPair (s 2) i (s 0) ∧
      V.atPair (s 2) j y ∧ V.mem (s 0) y ∧ ¬ Bit V (s 3) (s 4) i j)
        (by unfold Bit Address; int16410)
  change ∀ x, V.mem x D ↔ V.mem x Y ∧ ∃ i j y, V.mem i V.omega ∧ V.mem j V.omega ∧
    V.atPair d i x ∧ V.atPair d j y ∧ V.mem x y ∧ ¬ Bit V π r i j at h
  by_contra n
  have z := (h _).mpr ⟨(m.2 _ u).1,i,j,_,u,v,(m.2 _ u).2,(m.2 _ v).2,a,n⟩
  obtain ⟨x,b,l⟩ := V.laws.foundation D (fun t => V.laws.empty_spec _ (t ▸ z))
  obtain ⟨_,i₀,j₀,y,i₁,j₁,s,t,p,q⟩ := (h _).mp b
  rw [←map_at m t] at p
  obtain ⟨k,k₀,o,r₁⟩ := (c _ j₁ _).mp p
  have equal (i) (u : V.mem i V.omega) (w : V.atPair d i x) (j) (v : V.mem j V.omega) :
      Bit V π r j i ↔ V.mem (V.app d j) x := by
    constructor
    · intro r
      rw [←map_at m w]
      exact c.forward m v u r
    intro g
    exact Classical.byContradiction fun r =>
      l _ g ((h _).mpr ⟨(m.2 _ v).1,j,i,x,v,u,(m.2 _ v).2,w,g,r⟩)
  exact q ((e k i₀ k₀ i₁ (fun t v => (equal k k₀ r₁ t v).trans
    (equal i₀ i₁ s t v).symm) j₀ j₁).mp o)

end IU13B2.Dyadic.InternalTree.Loom
