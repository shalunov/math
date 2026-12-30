import B2SimultaneousMark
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

def pathOn (V : ZFCModel.{0}) (o γ T x y : V.obj) :=
  ∃ f, V.Map f o γ ∧ ∀ n, V.mem n o → ∃ w, V.Map w n γ ∧
    V.sub w f ∧ sectionEntry V T x y n w

theorem sliceFO (x n a : Nat) : Uniform (fun M s => takeBits M (s x) (s n) (s a)) := by
  unfold takeBits
  packetFO

theorem sectionFO (T x y n w : Nat) :
    Uniform (fun M s => sectionEntry M (s T) (s x) (s y) (s n) (s w)) := by
  unfold sectionEntry
  repeat first | apply sliceFO | apply memF | apply pairF | apply con | apply exF

theorem pathFO (o γ T x y : Nat) :
    Uniform (fun M s => pathOn M (s o) (s γ) (s T) (s x) (s y)) := by
  unfold pathOn
  repeat first | apply graph_mapF | apply sectionFO | apply subF | apply memF | apply con | apply toF | apply exF | apply allF

def missingPair (V : ZFCModel.{0}) (o γ T U x y : V.obj) :=
  V.sub x o ∧ V.sub y o ∧ ¬pathOn V o γ T x y ∧ ¬pathOn V o γ U x y

theorem missingPair.formula :
    Uniform (fun M s => missingPair M (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) := by
  unfold missingPair
  repeat first | apply pathFO | apply subF | apply notF | apply con

end IU13B2.Dyadic.InternalTree.Loom
