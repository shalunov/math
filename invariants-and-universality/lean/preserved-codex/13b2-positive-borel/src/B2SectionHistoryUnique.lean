import B2SectionHistoryRows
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


def readUnique (V : ZFCModel.{0}) (G : V.obj) :=
  ∀ k X u c Y v e, readRow V G k X u c → readRow V G k Y v e → X = Y ∧ u = v ∧ c = e

theorem readUnique.definable (V : ZFCModel.{0}) (g : Nat) :
    V.D (fun s => readUnique V (s g)) := by
  unfold readUnique
  repeat' first | apply readRow.definable | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.every
  int16410

def readAppend (V : ZFCModel.{0}) (G n X u c : V.obj) :=
  V.adjoin G (V.ordered n (V.ordered X (V.ordered u c)))

theorem readAppend.iff :
    readRow V (readAppend V W n X u c) k Y v e ↔
      readRow V W k Y v e ∨ k = n ∧ Y = X ∧ v = u ∧ e = c := by
  unfold readRow readAppend Sets.atPair
  rw [V.adjoin_iff]
  refine or_congr Iff.rfl ⟨fun z => ?_,by rintro ⟨rfl,rfl,rfl,rfl⟩; rfl⟩
  have q := ordered_inj (M:=V) z
  have d := ordered_inj (M:=V) q.2
  exact ⟨q.1,d.1,ordered_inj (M:=V) d.2⟩

theorem readChain.uniqueAppend (r : readChain V V.omega B Q D R W n F) (a : readUnique V F) :
    readUnique V (readAppend V F n X u c) := by
  intro k A v e Y v' e' x y
  rcases readAppend.iff.mp x with z|⟨rfl,rfl,rfl,rfl⟩
  · rcases readAppend.iff.mp y with t|⟨rfl,rfl,rfl,rfl⟩
    · exact a _ _ _ _ _ _ _ z t
    exact (IU16410.not_self V _ (r.2.1 _ _ _ _ z).1).elim
  rcases readAppend.iff.mp y with t|⟨_,rfl,rfl,rfl⟩
  · exact (IU16410.not_self V _ (r.2.1 _ _ _ _ t).1).elim
  exact ⟨rfl,rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
