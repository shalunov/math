import RelayRangeMatches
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

def limitedDigits (V : ZFCModel.{0}) (φ : Formula) (l checks : List Formula) (a : Plate V)
    (n π z x y : V.obj) (β : Prop) :=
  ∃ r D P L B c H i q, ∃ s : Fin 24 → V.obj,
    realProbe V (decidingLaws l) π z x y β r D P L B c H i s ∧ gridMatch V π r H (s 4) ∧
    V.mem q D ∧ Bit V π r q B ∧ digitDecision V π r D P L q i s φ ∧
    limitedMatch V checks π a r D P L s ∧ limitedShelf V π r D i shelfLaws ∧
    ∃ j, linkedLength V π a n r D j ∧ limitedDeck V π r D i (s 0) j P L (s 4) (s 21) (s 22)

theorem limited_iff {a : Plate V} (m : V.mem a.D (C V)) (φ : Formula)
    (l checks : List Formula) (n π z x y : V.obj) (β : Prop) :
    limitedDigits V φ l checks a n π z x y β ↔ mountedDigits V φ l checks a n π z x y β := by
  unfold limitedDigits mountedDigits
  iterate 10
    apply exists_congr
    intro
  rename_i r D P L B c H i q s
  by_cases h : V.mem D (C V)
  · simp only [limitedMatch_iff m,limitedShelf_iff h,limitedDeck_iff h]
  have u : ¬ realProbe V (decidingLaws l) π z x y β r D P L B c H i s :=
    fun b => h b.diagram.column.1
  simp only [u,false_and]

theorem linkedLength.valid {a : Plate V} (h : linkedLength V π a n r D j) :
    V.mem j (C V) := by
  obtain ⟨_,_,d,_,_,_,u,_⟩ := h
  exact below_real d.1 u

theorem liftable.lastTest (a b c d : Nat) (ι : Fin 24 → Nat)
    (n r D i P L : Nat) (κ : Fin 24 → Nat) :
    liftable (fun V _ π s => ∃ j, linkedLength V π (plateAt V s a b c d ι)
      (s n) (s r) (s D) j ∧ limitedDeck V π (s r) (s D) (s i) (s (κ 0)) j
        (s P) (s L) (s (κ 4)) (s (κ 21)) (s (κ 22))) := by
  apply liftable.allowed
  · exact fun _ _ _ _ _ h => h.1.valid
  exact (liftable.length (a+1) (b+1) (r+1) (D+1) (n+1) 0 (c+1) (d+1)
    (fun j => ι j+1)).both
    (liftable.deck (r+1) (D+1) (i+1) (κ 0+1) 0 (P+1) (L+1) (κ 4+1) (κ 21+1) (κ 22+1))

end IU13B2.Dyadic.InternalTree.Loom
