import RelayLensVector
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


theorem window_finite {α : Type} (s : Fin 24 → α) : finiteSlots (readWindow s) := by
  refine ⟨List.ofFn s,fun j => List.mem_ofFn.mpr ?_⟩
  unfold readWindow
  split <;> exact ⟨_,rfl⟩

theorem freePrefix.transports (h : freePrefix V U P L forms)
    {s : Fin 24 → V.obj} (m : ∀ j, V.mem (s j) U)
    (t : ∀ q, V.mem q P → everyReading V U P L q V.omega s φ)
    (M : Presentation O) (g : Generic O G) :
    let e := checkInclusion M g
    let E := extension M g
    ∀ Y F, forcingPair E (e.j U) Y (e.j P) (e.j L) F →
      Sat E Y (push F (push (e.j V.omega) (e.j ∘ readWindow s))) φ := by
  intro e E Y F b
  obtain ⟨x,p⟩ := b.generic.inhabited
  obtain ⟨q,q₀,rfl⟩ := (e.members _ _).mp (b.generic.inside _ p).2
  by_contra n
  obtain ⟨r,k⟩ := b.record
  have l : negReading E φ (e.j U) (e.j P) (e.j L) (e.j q) (e.j V.omega)
      (e.j ∘ readWindow s) F Y r := ⟨⟨p,b.generic⟩,k,n⟩
  obtain ⟨B₁,Y₁,_,⟨i,j⟩,w,z⟩ := bring_down M g (window_finite s) h.small h.trans h.carrier
    h.edges (h.trans _ h.carrier _ q₀) h.omega (window_valid (J := fun x => V.mem x U) (s := s) m) l
  obtain ⟨o,size⟩ := w.recover h.trans h.carrier h.edges h.order j
  exact z (t _ q₀ _ _ (ZFCModel.trans size h.small) o i)

theorem universalBeam.on_projection (h : freePrefix V U P L forms)
    (t : universalBeam V U P L π i A C₀ R Z k D)
    (m : ∀ j, V.mem (beamArgs V.empty π i A C₀ R Z k D j) U)
    (M : Presentation O) (g : Generic O G) :
    let e := checkInclusion M g
    let E := extension M g
    ∀ Y F, forcingPair E (e.j U) Y (e.j P) (e.j L) F →
      verifiedSection E Y (e.j π) E.omega E.empty (e.j i) (e.j A) (e.j C₀)
        (e.j R) (e.j Z) (e.j k) F (e.j D) := by
  intro e E Y F b
  have w := h.transports m t M g Y F b
  exact bench_inside b.extension e.natural e.zero w

end IU13B2.Dyadic.InternalTree.Loom
