import B2AxisCapture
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

theorem axisPacket.gap (a : axisPacket M R π κ γ ξ T U P Q)
    (g : Generic O S) {x y : (extension M g).obj} (rx : real (extension M g) x)
    (ry : real (extension M g) y) :
    freshGap (checkInclusion M g) ξ P Q x y ↔
      freshGap (checkInclusion M g) γ T U (extension M g).empty y := by
  have h := (a.image (checkInclusion M g)).cover (a.bounds g) x y
  constructor
  · rintro ⟨_,_,_,m,n⟩
    apply a.inner.gap _ (digit_is_real (extension M g).laws.infinity.1.1) ry
    · exact fun l => (h.mpr (.inl l)).elim m n
    exact fun l => (h.mpr (.inr l)).elim m n
  rintro ⟨_,_,_,m,n⟩
  apply a.outer.gap _ rx ry
  · exact fun l => (h.mp (.inl l)).elim m n
  exact fun l => (h.mp (.inr l)).elim m n

theorem axisPacket.exact (a : axisPacket M R π κ γ ξ T U P Q) (g : Generic O S) :
    exactProjections V (extension M g) R ξ P Q (check M g ξ) (check M g P) (check M g Q) ↔
      ¬∃ y, freshGap (checkInclusion M g) γ T U (extension M g).empty y := by
  apply (a.outer.exact_iff (checkInclusion M g)).trans
  exact not_congr ⟨fun ⟨_,_,h⟩ => ⟨_,(a.gap g h.1 h.2.1).mp h⟩,
    fun ⟨_,h⟩ => ⟨_,_,(a.gap g h.1 h.2.1).mpr h⟩⟩

theorem freshGap.new_second {y : N₀.obj} (h : freshGap ι γ T U N₀.empty y) :
    ¬∃ z, real V z ∧ ι.j z = y := by
  rintro ⟨z,r,l⟩
  exact h.2.2.1 ⟨V.empty,z,digit_is_real V.laws.infinity.1.1,r,ι.zero,l⟩

theorem freshGap.split_second {y : V.obj} {g : Generic O S} {p : V.obj}
    (h : freshGap (checkInclusion M g) γ T U (extension M g).empty (g.name y)) (l : p ∈ S) :
    ∃ r s, s ∈ S ∧ bitFork M p y r s := by
  obtain ⟨u,z⟩ := possibleBits.make M y p
  by_contra n
  exact h.new_second ⟨u,z.fixed g l h.2.1 n⟩

end IU13B2.Dyadic.InternalTree.Loom
