import RelayShelfCuts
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

def certifiedSlices (V : ZFCModel.{0}) (U P L J : V.obj) :=
  ∀ a, V.mem a J ∨ a = J → ∃ Q R, V.mem Q U ∧ V.mem R U ∧
    Cut V P a Q ∧ edgeCut V L Q R ∧ exactGraph V Q R ∧ freePrefix V U Q R shelfLaws

theorem finiteProbe.slices {σ : Fin 24 → V.obj}
    (b : finiteProbe V (decidingLaws (sliceLaws ++ l)) z x y β U Y P L B (readWindow σ))
    (k : σ 4 = π) (g : Grid V π) (j : V.mem J U) (h : readyFor V U shelfLaws) :
    certifiedSlices V U P L J := by
  have u : V.mem (σ 4) U := b.enters 4
  rw [k] at u
  intro a m
  have v : V.mem a U := m.elim (b.pair.ground _ j _) (fun e => e.symm ▸ j)
  obtain ⟨Q,R,e,f,c,d,o⟩ := read_prefix b.pair.ground b.omega u g
    (r₀ := requestSlots V P L (readWindow σ))
    (fun θ n => b.axioms _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ n))))
    b.pair.carrier b.pair.order b.pair.laws v
  exact ⟨Q,R,e,f,c,d,o,h Q R e f o⟩

theorem certifiedSlices.produce [Countable V.obj]
    (h : certifiedSlices V U P L J) (m : V.mem π U) (d : Grid V π)
    (a : V.obj) (j : V.mem a J ∨ a = J) :
    ∃ Q R, V.mem Q U ∧ V.mem R U ∧ Cut V P a Q ∧ edgeCut V L Q R ∧ exactGraph V Q R ∧
      ∀ {O : IU11121.Forcing.Order V.toSets}, ∀ M : Presentation O,
      ∀ {G}, ∀ g : Generic O G,
        let e := checkInclusion M g
        let E := extension M g
        ∀ F, LocalFilter E (e.j Q) (e.j R) (e.j U) (SetOf E F) →
          ∃ X, forcingPair E (e.j U) X (e.j Q) (e.j R) F ∧ Count E X ∧
            FirstTrace.Fragment E X ∧ ∀ W : Stock E, ∃ X₀ P' Q' T L',
              localJoint E X W X₀ P' Q' T L' ∧ masterJoint E X W T L' := by
  obtain ⟨Q,R,u,v,b,c,o,w⟩ := h a j
  exact ⟨Q,R,u,v,b,c,o,fun {_} M {_} g => w.joint M g d m⟩

theorem robustDigits.slices {a : Plate V}
    (t : signedPanel V forms π S P L r₀ a) (w : alphabet V J S)
    (b : robustDigits V φ (sliceLaws ++ l) forms a π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    ∃ U Y Q R B q, ∃ s : Fin 24 → V.obj,
      Count V Y ∧ finiteProbe V (decidingLaws (sliceLaws ++ l)) z x y β U Y Q R B (readWindow s) ∧
      s 4 = π ∧ V.mem q B ∧ everyReading V U Q R q V.omega s φ ∧
      V.sub S U ∧ agreesOn V forms S U P L Q R r₀ (readWindow s) ∧
      certifiedSlices V U Q R J := by
  obtain ⟨_,_,_,_,_,_,_,n,h,k,i,o,p,q₀,f⟩ := b.decode t w.transitive g m v u
  exact ⟨_,_,_,_,_,_,_,n,h,k,i,o,p,q₀,h.slices k g (p _ w.length) f⟩

end IU13B2.Dyadic.InternalTree.Loom
