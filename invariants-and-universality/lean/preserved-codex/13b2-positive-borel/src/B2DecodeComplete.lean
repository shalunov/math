import B2DecodeTransport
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



theorem stageRecords.full (h : Inaccessible V κ) (v : levels V κ H) :
    stageRecords V (V.app H κ) (V.app H κ) :=
  fun _ a _ i K _ E _ F _ => stageRecord.rank h v a i (fun _ m => m) K E F

theorem stageRecords.shift (e : Elementary V X Y j) (x : V.isTrans X) (y : V.isTrans Y)
    (m : V.mem a X) : stageRecords V X X ↔ stageRecords V Y Y := by
  have p : relativeTicket V (fun X _ => stageRecords V X X) := by
    unfold stageRecords stageRecord subtreeRoster subtreeCode
    repeat' first | apply stageDecoding.ticket | apply subtreeDown.ticket | apply relativeTicket.atPair |
      apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.mem |
      apply relativeTicket.both | apply relativeTicket.iff | apply relativeTicket.some |
      apply relativeTicket.inside | apply relativeTicket.unpair | apply relativeTicket.anyEdge |
      apply relativeTicket.each
  exact (innerEmbedding.ofFull e x y).read p (V.env a) (fun _ => m)

structure scaleCodes (V : ZFCModel.{0}) (X : V.obj) : Prop where
  outside : V.isTrans X
  encode : stageEncoder V X
  decode : stageDecoder V X
  records : stageRecords V X X

theorem scaleCodes.rank (h : Inaccessible V κ) (v : levels V κ H) :
    scaleCodes V (V.app H κ) :=
  ⟨v.trans h.1.1 (at_top _ _),stageEncoder.regular v h.2.2.1 h.2.1,
    stageDecoder.regular v h.2.2.1 h.2.1,stageRecords.full h v⟩

theorem scaleCodes.image (p : scaleCodes V X) (y : V.isTrans Y) (e : Elementary V X Y j)
    (m : V.mem a X) : scaleCodes V Y :=
  ⟨y,(stageEncoder.shift e p.outside y m).mp p.encode,
    (stageDecoder.shift e p.outside y m).mp p.decode,
    (stageRecords.shift e p.outside y m).mp p.records⟩

end IU13B2.Dyadic.InternalTree.Loom
