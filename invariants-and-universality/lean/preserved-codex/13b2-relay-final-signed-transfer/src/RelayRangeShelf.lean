import RelayRangeDeck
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

def limitedShelf (V : ZFCModel.{0}) (π r D i : V.obj) (l : List Formula) :=
  (∀ θ ∈ labelLaws, diagramSat V π r D (V.env i) θ) ∧
    ∀ P, V.mem P (C V) → ∀ L, V.mem L (C V) → ∀ q, V.mem q (C V) →
      V.mem P D → V.mem L D → V.mem q D →
      diagramSat V π r D (push P (V.env L)) ciExactGraph.choose →
      ∀ θ ∈ l, digitDecision V π r D P L q i (fun _ => i) θ

theorem limitedShelf_iff (m : V.mem D (C V)) (π r i : V.obj) (l : List Formula) :
    limitedShelf V π r D i l ↔ shelfDigits V π r D i l := by
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h P L q a b c
    exact h _ (below_real m a) _ (below_real m b) _ (below_real m c) a b c
  exact fun h P _ L _ q _ => h P L q

theorem liftable.shelf (r D i : Nat) (l : List Formula) :
    liftable (fun V _ π s => limitedShelf V π (s r) (s D) (s i) l) := by
  unfold limitedShelf
  apply liftable.both
  · apply liftable.allList
    exact fun θ _ => liftable.column r D (fun _ => i) θ
  iterate 3 apply liftable.allReal
  iterate 3
    apply liftable.imp
    · apply liftable.mem
  apply liftable.imp
  · apply (liftable.column (r+3) (D+3) (push 2 (fun _ => 1)) ciExactGraph.choose).congr
    intro V A π s
    have e : s ∘ push 2 (fun _ => 1) = push (s 2) (V.env (s 1)) := by
      funext j
      cases j <;> rfl
    rw [e]
  apply liftable.allList
  exact fun θ _ => liftable.decision (r+3) (D+3) 2 1 0 (i+3) (fun _ => i+3) θ

theorem liftable.length (r D t T n j : Nat) (p l : Nat) (κ : Fin 24 → Nat) :
    liftable (fun V _ π s => linkedLength V π ⟨s r,s D,s p,s l,s ∘ κ⟩ (s n) (s t) (s T) (s j)) := by
  unfold linkedLength
  apply liftable.allowed
  · exact fun _ _ _ _ _ ⟨_,a,_⟩ => a.1
  apply liftable.allowed
  · exact fun _ _ _ _ _ h => h.2.2.1.real
  exact (liftable.down (t+2) 1).both ((liftable.sub 1 (T+2)).both
    ((liftable.link (r+2) (D+2) (t+2) 1 0).both
      (liftable.linked (D+2) 1 0 (n+2) (j+2))))

end IU13B2.Dyadic.InternalTree.Loom
