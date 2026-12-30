import B2LocalRank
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

/-- Simultaneously record the local indiscernible test and both
    heights appearing in the two alternating realization tests. -/
def playType (V : ZFCModel.{0}) (s : Nat → V.obj) (T i : V.obj) :=
  V.Ordinal i ∧ V.mem (s 4) i ∧
  ∃ b p q r T₀ T₁ T₃ w, playCap V i b ∧ p = V.succ i ∧ q = V.succ p ∧ r = V.succ q ∧
    w = V.ordered T₁ T₃ ∧ T = V.ordered T₀ w ∧
    rankTape V (s 0) (s 1) (s 2) (s 3) i b T₀ ∧
    rankTape V (s 0) (s 1) (s 2) (s 3) i p T₁ ∧
    rankTape V (s 0) (s 1) (s 2) (s 3) i r T₃

theorem playType.definable (V : ZFCModel.{0}) : definableTypes V (playType V) := by
  intro d x y
  unfold playType
  apply D.both
  · unfold Sets.Ordinal Sets.isTrans; sets16410
  apply D.both
  · sets16410
  iterate 8 apply D.some
  apply D.both
  · unfold playCap Sets.Ordinal Sets.isTrans; sets16410
  iterate 5
    apply D.both
    · sets16410
  exact D.both (rankTape.definable V (0+d+8) (1+d+8) (2+d+8) (3+d+8) (y+8) 7 3)
    (D.both (rankTape.definable V (0+d+8) (1+d+8) (2+d+8) (3+d+8) (y+8) 6 2)
      (rankTape.definable V (0+d+8) (1+d+8) (2+d+8) (3+d+8) (y+8) 4 1))

def playEnv (V : ZFCModel.{0}) (K A γ : V.obj) : Nat → V.obj :=
  push V.omega (push V.empty (push K (push A (V.env γ))))


end IU13B2.Dyadic.InternalTree.Loom
