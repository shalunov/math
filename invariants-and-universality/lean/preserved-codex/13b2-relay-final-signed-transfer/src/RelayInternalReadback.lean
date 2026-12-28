import RelayInternalSatisfaction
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

def congruentRows (V : ZFCModel.{0}) (π r : V.obj) :=
  ∀ i j, V.mem i V.omega → V.mem j V.omega → sameEntry V π r i j →
    ∀ k, V.mem k V.omega → (Bit V π r i k ↔ Bit V π r j k)

theorem Diagram.congruent (h : Diagram V π Y d r) : congruentRows V π r := by
  intro i j a b m k e
  rw [h.bit _ _ a e,h.bit _ _ b e,(h.eq_iff a b).mp m]

theorem wellFoundedDiagram.segment (w : wellFoundedDiagram V π r) :
    ∃ Y d, V.Map d V.omega Y ∧ ∀ i, V.mem i V.omega → ∀ x,
      V.mem x (V.app d i) ↔ ∃ j, V.mem j V.omega ∧ Bit V π r j i ∧ V.atPair d j x := by
  obtain ⟨L,k⟩ := V.relate V.omega V.omega (push π (V.env r))
    (fun s => Bit V (s 2) (s 3) (s 1) (s 0)) (by unfold Bit Address; int16410)
  change V.Rel V.omega V.omega L (fun i j => Bit V π r j i) at k
  obtain ⟨_,_,U,h,e,t⟩ := universe_above V L
  have b := stage h t
  obtain ⟨A,Y,d,_,_,c⟩ := assembly b t e
  have sub : V.sub V.omega A := by
    obtain ⟨D,u⟩ := V.cut V.omega (V.env A) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
    change ∀ i, V.mem i D ↔ V.mem i V.omega ∧ ¬ V.mem i A at u
    intro i a
    by_contra v
    obtain ⟨j,s,l⟩ := w _ ((V.laws.power_spec _ _).mpr (fun _ i => ((u _).mp i).1))
      (fun z => V.laws.empty_spec _ (z ▸ (u _).mpr ⟨a,v⟩))
    obtain ⟨g,o⟩ := (u _).mp s
    apply c.insert b t e g o
    intro x m n
    exact Classical.byContradiction (fun q => l _ ((u _).mpr ⟨m,q⟩) ((k.2 _ _ g m).mp n))
  have eq := V.laws.ext V.omega A fun _ => ⟨sub _,fun n => ((c.domain _).mp n).1⟩
  subst A
  refine ⟨_,_,c.graph,?_⟩
  intro i m x
  exact ((c.segment _ _ m (c.graph.2 _ m).2).2 _).trans
    (exists_congr fun j => and_congr_right fun n => and_congr (k.2 _ _ m n) Iff.rfl)

end IU13B2.Dyadic.InternalTree.Loom
