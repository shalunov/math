import RelayFallenTransport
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

open IU11121.Hull

theorem everyReading.rises {s : Fin 24 → V.obj}
    (a : everyReading V U P L q i s φ) (h : forcingPair V U Y P L B) (m : Count V U)
    (q₀ : V.mem q B) (o : V.mem i U) (u : ∀ j, V.mem (s j) U)
    (M : Presentation O) (g₀ : Generic O G) :
    let e := checkInclusion M g₀
    let E := extension M g₀
    ∀ X B', forcingPair E (e.j U) X (e.j P) (e.j L) B' → E.mem (e.j q) B' →
      Sat E X (push B' (push (e.j i) (readWindow (e.j ∘ s)))) φ := by
  intro e E X B' p v
  have z : finiteSlots (readWindow s) := by
    refine ⟨List.ofFn s,fun j => List.mem_ofFn.mpr ?_⟩
    unfold readWindow
    split <;> exact ⟨_,rfl⟩
  have b := window_valid (s := s) (J := fun x => V.mem x U) u
  by_contra n
  obtain ⟨t,c⟩ := p.record
  rw [window_map] at n
  have d : negReading E φ (e.j U) (e.j P) (e.j L) (e.j q) (e.j i) (e.j ∘ readWindow s) B' X t :=
    ⟨⟨v,p.generic⟩,c,n⟩
  obtain ⟨B₁,Y₁,g,⟨j,k⟩,w,l⟩ := bring_down M g₀ z m h.ground h.carrier h.order
    (h.generic.inside _ q₀).1 o b d
  obtain ⟨o',size⟩ := w.recover h.ground h.carrier h.order h.laws k
  exact l (a _ _ (ZFCModel.trans size m) o' j)

end IU13B2.Dyadic.InternalTree.Loom
