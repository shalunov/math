import B2OwnClubParts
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
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


def clubAddress (V : ZFCModel.{0}) (κ γ o u f D y : V.obj) :=
  ∃ x n z b H m, V.mem n γ ∧ n ≠ o ∧ m = V.succ n ∧
    V.Map z n κ ∧ prefixWord V κ o x n z b ∧ digitWord V κ γ m b ∧
    indexTape V κ o u m b H ∧ V.atPair H m y ∧
    (∃ t, V.atPair b n t ∧ closesGraph V f t) ∧ V.atPair D x z

def clubCode (V : ZFCModel.{0}) (κ f D B : V.obj) :=
  ∀ y, V.mem y B ↔ V.mem y κ ∧ (y = V.omega ∨
    (V.mem V.omega y ∧ shiftClosed V y ∧ closesGraph V f y) ∨
    clubAddress V κ V.omega V.empty (V.succ V.empty) f D y)

theorem clubCode.make (V : ZFCModel.{0}) (κ f D : V.obj) :
    ∃ B, clubCode V κ f D B := by
  have a (i j : Nat) : V.D (fun s => closesGraph V (s i) (s j)) := by
    unfold closesGraph
    sets16410
  have c (i : Nat) : V.D (fun s => shiftClosed V (s i)) := by
    unfold shiftClosed shiftGraph shiftRow
    sets16410
  have d (k x y n z b : Nat) : V.D (fun s => prefixWord V (s k) (s x) (s y) (s n) (s z) (s b)) := by
    unfold prefixWord
    sets16410
  exact V.cut κ (push κ (push V.omega (push V.empty (push (V.succ V.empty) (push f (V.env D))))))
    (fun s => s 0 = s 2 ∨ (V.mem (s 2) (s 0) ∧ shiftClosed V (s 0) ∧ closesGraph V (s 5) (s 0)) ∨
      clubAddress V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) (by
      unfold clubAddress
      repeat' first | apply a | apply c | apply d | apply digitWord.form | apply indexTape.form |
        apply ZFCModel.D.graph | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.some
      all_goals sets16410)

end IU13B2.Dyadic.InternalTree.Loom
