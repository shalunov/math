import B2WidthFragment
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}

/-- Upper records include the predecessor and string tag. The response
    is a smaller width and a new table, never the old full diagram. -/
def upperCode (V : ZFCModel.{0}) (o e δ W C B A X τ u α : V.obj) :=
  V.mem τ α ∧ ∃ f m κ p N y η, u = V.ordered f m ∧ m = V.ordered κ y ∧
    y = V.ordered p N ∧ η = V.succ α ∧ rankFragment V o e δ W C B A X f κ N α η

def replyCode (V : ZFCModel.{0}) (o e δ W C B A X τ u β : V.obj) :=
  V.mem τ β ∧ ∃ f m μ N a b η, u = V.ordered f m ∧ m = V.ordered μ N ∧
    a = V.succ β ∧ b = V.succ a ∧ η = V.succ b ∧ rankFragment V o e δ W C B A X f μ N β η

theorem upperCode.code (V : ZFCModel.{0}) (o e δ W C B A X τ u α : Nat) :
    V.D (fun s => upperCode V (s o) (s e) (s δ) (s W) (s C) (s B) (s A)
      (s X) (s τ) (s u) (s α)) := by
  unfold upperCode
  apply D.both
  · sets16410
  iterate 7 apply D.some
  iterate 4
    apply D.both
    · sets16410
  exact rankFragment.code V (o+7) (e+7) (δ+7) (W+7) (C+7) (B+7) (A+7)
    (X+7) 6 4 2 (α+7) 0

theorem replyCode.code (V : ZFCModel.{0}) (o e δ W C B A X τ u β : Nat) :
    V.D (fun s => replyCode V (s o) (s e) (s δ) (s W) (s C) (s B) (s A)
      (s X) (s τ) (s u) (s β)) := by
  unfold replyCode
  apply D.both
  · sets16410
  iterate 7 apply D.some
  iterate 5
    apply D.both
    · sets16410
  exact rankFragment.code V (o+7) (e+7) (δ+7) (W+7) (C+7) (B+7) (A+7)
    (X+7) 6 4 3 (β+7) 0


end IU13B2.Dyadic.InternalTree.Loom
