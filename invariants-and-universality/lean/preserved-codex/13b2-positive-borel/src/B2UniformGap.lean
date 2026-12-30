import B2GapOrder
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

theorem forcingZone.met (w : forcingZone M γ T U X Z) (h : signedTrees V R γ T U)
    (k : searchPacket M π d K L B β X) (g : Generic O S) :
    (∃ x y, freshGap (checkInclusion M g) γ T U x y) ↔ ∃ p ∈ S, V.mem p Z := by
  constructor
  · rintro ⟨x,y,t⟩
    have v := (k.allNames g).2.2.2.2.2.1
    obtain ⟨a,ax,rfl⟩ := v _ t.1
    obtain ⟨b,bx,rfl⟩ := v _ t.2.1
    obtain ⟨p,s,r⟩ := (forcesGap.truth h M g).mp t
    exact ⟨p,s,(w _).mpr ⟨a,b,ax,bx,r⟩⟩
  rintro ⟨p,s,r⟩
  obtain ⟨a,b,_,_,m⟩ := (w _).mp r
  exact ⟨_,_,(forcesGap.truth h M g).mpr ⟨p,s,m⟩⟩

theorem forcingZone.cover (w : forcingZone M γ T U X Z) (h : signedTrees V R γ T U)
    (k : searchPacket M π d K L B β X) (g : Generic O S) :
    exactProjections V (extension M g) R γ T U (check M g γ) (check M g T) (check M g U) ↔
      ¬∃ p ∈ S, V.mem p Z :=
  (h.exact_iff (checkInclusion M g)).trans (not_congr (w.met h k g))

theorem forcingZone.all [Countable V.obj] (w : forcingZone M γ T U X Z)
    (h : signedTrees V R γ T U) (k : searchPacket M π d K L B β X) :
    (∀ {S : Set V.obj} (g : Generic O S),
      exactProjections V (extension M g) R γ T U (check M g γ) (check M g T) (check M g U)) ↔
      Z = V.empty := by
  constructor
  · intro l
    apply V.laws.ext
    intro p
    constructor
    · intro v
      obtain ⟨_,_,_,_,m,_⟩ := (w _).mp v
      obtain ⟨_,g,s⟩ := generate O m
      exact ((w.cover h k g).mp (l g) ⟨p,s,v⟩).elim
    intro e
    exact (V.laws.empty_spec _ e).elim
  rintro rfl _ g
  apply (w.cover h k g).mpr
  rintro ⟨_,_,p⟩
  exact V.laws.empty_spec _ p

end IU13B2.Dyadic.InternalTree.Loom
