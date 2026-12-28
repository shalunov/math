import RelayFallenNegative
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

theorem finiteSlots.bound (h : finiteSlots r₀) :
    ∃ X, ∀ j, V.mem (r₀ j) X := by
  obtain ⟨L,m⟩ := h
  have a : ∀ l : List V.obj, ∃ X, ∀ x ∈ l, V.mem x X := by
    intro l
    induction l with
    | nil => exact ⟨V.empty,fun _ i => (List.not_mem_nil i).elim⟩
    | cons x l ih =>
      obtain ⟨X,b⟩ := ih
      refine ⟨V.sUnion (V.pair X (V.pair x x)),?_⟩
      intro y i
      apply (V.laws.union_spec _ _).mpr
      rcases List.mem_cons.mp i with rfl|w
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),b _ w⟩
  obtain ⟨X,z⟩ := a L
  exact ⟨X,fun j => z _ (m j)⟩

theorem negReading.reflect (w : negReading V φ U P L q i r₀ B Y g)
    (z : finiteSlots r₀) (a b : V.obj) :
    (negCode φ).holds V.mem (push a (push b (decisionSlots U P L q i r₀))) := by
  let r := push a (push b (decisionSlots U P L q i r₀))
  have h : finiteSlots r :=
    ((((((z.prepend i).prepend q).prepend L).prepend P).prepend U).prepend b).prepend a
  obtain ⟨S,n⟩ := (((h.prepend B).prepend Y).prepend g).bound
  obtain ⟨H,s,p⟩ := reflects_pool V (universalParts (negCode φ)) S
  have m (j) : V.mem (r j) H := s _ (n (j+3))
  apply (p.agree _ (fun _ i => i) r m).mp
  exact ((ciNegative φ).choose_spec V H p.1 r m).mpr
    ⟨_,s _ (n 2),_,s _ (n 1),_,s _ (n 0),w⟩

end IU13B2.Dyadic.InternalTree.Loom
