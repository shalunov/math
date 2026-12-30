import B2OrdinaryOrder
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


def nextRegular (V : ZFCModel.{0}) (p z x : V.obj) :=
  V.mem p x ∧ (V.Ordinal z → V.mem z x) ∧ V.Cofinality x x

def firstRegular (V : ZFCModel.{0}) (p z x : V.obj) :=
  nextRegular V p z x ∧ ∀ y, V.mem y x → ¬nextRegular V p z y

theorem nextRegular.definable (p i j : Nat) :
    V.D (fun s => nextRegular V (s p) (s i) (s j)) := by
  apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
  apply ZFCModel.D.both
  · unfold IU16410.Sets.Ordinal IU16410.Sets.isTrans
    sets16410
  obtain ⟨φ,d⟩ := cofinal_form j j
  exact ⟨φ,d V⟩

theorem firstRegular.definable (p i j : Nat) :
    V.D (fun s => firstRegular V (s p) (s i) (s j)) := by
  apply ZFCModel.D.both (nextRegular.definable p i j)
  apply ZFCModel.D.every
  apply ZFCModel.D.imp (ZFCModel.D.atom _ _ _)
  apply ZFCModel.D.neg
  apply nextRegular.definable

theorem firstRegular.unique (z x y : V.obj) (a : firstRegular V p z x)
    (b : firstRegular V p z y) : x = y := by
  rcases ord_trichotomy_native a.1.2.2.1.1 b.1.2.2.1.1 with e|l₁|l₂
  · exact e
  · exact (b.2 _ l₁ a.1).elim
  exact (a.2 _ l₂ b.1).elim

theorem firstRegular.up (z x : V.obj) (o : V.Ordinal z) (a : firstRegular V p z x) :
    V.Ordinal x ∧ V.mem z x := ⟨a.1.2.2.1.1,a.1.2.1 o⟩

end IU13B2.Dyadic.InternalTree.Loom
