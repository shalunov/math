import B2RowSystem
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

def replyType (V : ZFCModel.{0}) (s : Nat → V.obj) (T j : V.obj) :=
  V.Ordinal j ∧ V.mem (s 4) j ∧ ∃ p q r, p = V.succ j ∧ q = V.succ p ∧
    r = V.succ q ∧ rankTape V (s 0) (s 1) (s 2) (s 3) j r T

theorem replyType.definable (V : ZFCModel.{0}) : definableTypes V (replyType V) := by
  intro d x y
  unfold replyType
  apply D.both
  · unfold Sets.Ordinal Sets.isTrans; sets16410
  apply D.both
  · sets16410
  iterate 3 apply D.some
  iterate 3
    apply D.both
    · sets16410
  exact rankTape.definable V (0+d+3) (1+d+3) (2+d+3) (3+d+3) (y+3) 0 (x+3)

def replyBound (V : ZFCModel.{0}) (K A γ B b : V.obj) :=
  fullBox V K A B ∧ V.Ordinal b ∧ ∀ T, V.mem T (V.power B) →
    (∃ i, replyType V (playEnv V K A γ) T i) →
    ∃ j, V.mem j b ∧ firstTypeLevel V (replyType V) (playEnv V K A γ) T j

theorem replyBound.make (V : ZFCModel.{0}) (K A γ : V.obj) :
    ∃ B b, replyBound V K A γ B b := by
  obtain ⟨B,q⟩ := fullBox.make V K A
  obtain ⟨b,o,l⟩ := (replyType.definable V).bound
    (s := playEnv V K A γ) (fun _ _ r => r.1) (V.power B)
  exact ⟨B,b,q,o,l⟩


end IU13B2.Dyadic.InternalTree.Loom
