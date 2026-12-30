import B2DecodeRecord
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



theorem stageRecord.shift (e : Elementary V X Y j) (x : V.isTrans X) (y : V.isTrans Y)
    (a : V.mem A X) (i : V.mem I X) (k : V.mem K X) (u : V.mem E X) (l : V.mem F X) :
    stageRecord V X A I K E F ↔ stageRecord V Y (V.app j A) (V.app j I) (V.app j K)
      (V.app j E) (V.app j F) := by
  have p : relativeTicket V (fun X s => stageRecord V X (s 0) (s 1) (s 2) (s 3) (s 4)) := by
    unfold stageRecord subtreeRoster subtreeCode
    repeat' first | apply stageDecoding.ticket | apply subtreeDown.ticket | apply relativeTicket.atPair |
      apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.mem |
      apply relativeTicket.both | apply relativeTicket.iff | apply relativeTicket.some |
      apply relativeTicket.inside | apply relativeTicket.unpair | apply relativeTicket.anyEdge
  exact (innerEmbedding.ofFull e x y).read p (push A (push I (push K (push E (V.env F)))))
    (by rintro (_|_|_|_|n); exact a; exact i; exact k; exact u; exact l)

def stageRecords (V : ZFCModel.{0}) (D C : V.obj) :=
  ∀ A, V.mem A C → ∀ I, V.mem I C → ∀ K, V.mem K D → ∀ E, V.mem E D → ∀ F, V.mem F D →
    stageRecord V D A I K E F

def recordHeight (V : ZFCModel.{0}) (X β C : V.obj) :=
  ∀ α, V.mem α X → V.Ordinal α → V.mem β α →
    ∀ D, V.mem D X → stageLevel V X α D → stageRecords V D C

variable {C : V.obj}

theorem recordHeight.shift (e : Elementary V X Y j) (x : V.isTrans X) (y : V.isTrans Y)
    (a : V.mem β X) (i : V.mem C X) :
    recordHeight V X β C ↔ recordHeight V Y (V.app j β) (V.app j C) := by
  have p : relativeTicket V (fun X s => recordHeight V X (s 0) (s 1)) := by
    unfold recordHeight stageRecords
    apply relativeTicket.each
    apply relativeTicket.imp
    · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
    repeat' first | apply stageRecord.form | apply stageLevel.ticket | apply relativeTicket.inside |
      apply relativeTicket.mem | apply relativeTicket.imp | apply relativeTicket.each
  exact (innerEmbedding.ofFull e x y).read p (push β (V.env C))
    (by rintro (_|_); exact a; exact i)

theorem recordHeight.rank (h : Inaccessible V κ) (v : levels V κ H) (b : V.mem β κ)
    (w : Inaccessible V β) : recordHeight V (V.app H κ) β (V.app H β) := by
  intro α m o e D _ t A a I i K _ E _ F _
  have z := stageLevel.root h v o m
  rw [stageLevel.identify h v z t]
  obtain ⟨Y,y⟩ := v.restrict h.1.1 b
  have s' := v.mono h.1.1 (below_top z) e
  rw [v.agree y h.1.1 (below_top b) (at_top _ _)] at s' a i
  exact stageRecord.rank w y a i s' _ _ _

end IU13B2.Dyadic.InternalTree.Loom
