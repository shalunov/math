import B2ForcedSecond
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}

theorem originalSign.actual_axes [Countable V.obj] (r : originalSign V R) (h : allLiteralTails V)
    (M : Presentation O) :
    ∃ γ T U d e K L B β X Z 𝒥 π κ ξ P Q,
      comparisonPacket M R γ T U d e K L B β X Z 𝒥 ∧
      axisPacket M R π κ γ ξ T U P Q ∧
      ∀ {S : Set V.obj} (g : Generic O S),
        let E := extension M g
        let j := check M g
        (∀ x y, real V y → ordinalProjection E (j ξ) (j P) x (j y) ∨
          ordinalProjection E (j ξ) (j Q) x (j y)) ∧
        (exactProjections V E R ξ P Q (j ξ) (j P) (j Q) ↔
          ¬secondChallenge M γ T U d e K L B X 𝒥 S) ∧
        (∀ x y, levelTree E (j ξ) (sectionLevels E (j P) x y) ∧
          levelTree E (j ξ) (sectionLevels E (j Q) x y)) := by
  obtain ⟨π,a⟩ := r.axis
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,c⟩ := r.packet h M
  obtain ⟨κ,ξ,P,Q,u⟩ := c.axes a
  exact ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,c,u,fun {_} g =>
    ⟨fun x _ m => u.any_first g x m,(u.exact g).trans (not_congr (c.at_zero g)),
      (u.image (checkInclusion M g)).sections⟩⟩

theorem originalSign.levy_game [Countable V.obj] (r : originalSign V R) (h : allLiteralTails V)
    (a : actualAlphabet V δ) :
    let M := levyPresentation V δ
    let E := extension M a.gen
    let i := checkInclusion M a.gen
    ∃ γ T U d e K L B β X Z 𝒥 π κ ξ P Q b b',
      comparisonPacket M R γ T U d e K L B β X Z 𝒥 ∧
      axisPacket M R π κ γ ξ T U P Q ∧ dropped V b ∧ dropped E b' ∧
      ∀ tasks : Set (copyRequest V),
        pairedArenas V E tasks b ξ P Q (i.j (V.app a.H δ)) a.F b' (i.j ξ) (i.j P) (i.j Q) →
        (∀ j ∈ tasks, properDiagram j) →
        won V R ∨ rankObjection V tasks b ξ P Q ∨
          (collision i ξ P Q ∧ secondChallenge M γ T U d e K L B X 𝒥 a.filter) := by
  intro M E i
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,c,u,_⟩ := r.actual_axes h M
  obtain ⟨b,bm,q⟩ := dropBit_exists V
  obtain ⟨b',m',q'⟩ := dropBit_exists E
  refine ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,b,b',c,u,⟨bm,q⟩,⟨m',q'⟩,?_⟩
  intro tasks p l
  rcases p.rank_test (ι := i) u.outer a.table ⟨bm,q⟩ ⟨m',q'⟩ l with z|z|z
  · exact .inl z
  · exact .inr (.inl z)
  refine .inr (.inr ⟨z,(c.at_zero a.gen).mp ?_⟩)
  obtain ⟨_,_,x,y,_,_,_,_,_,_,v⟩ := z
  exact ⟨y,(u.gap a.gen v.1 v.2.1).mp v⟩

end IU13B2.Dyadic.InternalTree.Loom
