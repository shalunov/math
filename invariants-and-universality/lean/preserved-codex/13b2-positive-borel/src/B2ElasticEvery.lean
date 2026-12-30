import B2ElasticSmall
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


def everyOccurrence (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj)
    (δ K L c b q Z₀ : V.obj) :=
  ∀ m, V.mem m D →
  ∀ ν, V.mem ν D →
  ∀ p, V.mem p D →
  ∀ k, V.mem k D →
  ∀ n, V.mem n D →
  ∀ u, V.mem u D →
  ∀ v, V.mem v D →
  ∀ N, V.mem N D →
  ∀ w, V.mem w D →
  ∀ a, V.mem a D →
  ∀ f, V.mem f D →
  ∀ α, V.mem α D →
  ∀ μ, V.mem μ D →
  ∀ Y, V.mem Y D →
  ∀ A, V.mem A D →
  ∀ r, V.mem r D →
  ∀ e, V.mem e D →
  a = V.ordered w m → r = V.ordered μ Y → e = V.ordered f r →
  V.mem μ δ → stageLevel V D μ A → V.Map Z₀ (t 0) A → V.atPair Y q Z₀ →
  V.atPair L e α → V.sub f w → V.atPair K a α → proposedWord V D t c m ν p k n u v N →
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z D ∧
      letterRequest V D t c m ν p k n u v N χ z ∧ stretches V D δ (t 0) μ Y b χ z

theorem everyOccurrence.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => everyOccurrence V D (fun n => s (n+7))
      (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)) := by
  unfold everyOccurrence
  iterate 17 apply relativeTicket.each
  iterate 10
    apply relativeTicket.imp
    · first | apply relativeTicket.map | apply relativeTicket.pair | apply stageLevel.ticket |
        apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.sub
  apply relativeTicket.imp
  · exact proposedWord.ticket V (fun n => n+24) 20 16 15 14 13 12 11 10 9
  apply relativeTicket.hit
  apply relativeTicket.some
  apply relativeTicket.both
  · exact letterRequest.ticket V (fun n => n+26) 22 18 17 16 15 14 13 12 11 1 0
  apply stretches.ticket

theorem everyOccurrence.shift (r : everyOccurrence V D t δ K L c b q Z₀)
    (e : Elementary V D T i) (a : V.isTrans D) (b₁ : V.isTrans T)
    (g : ∀ n, V.mem (t n) D) (fix : ∀ n, V.app i (t n) = t n)
    (δd : V.mem δ D) (Kd : V.mem K D) (Ld : V.mem L D)
     (cd : V.mem c D) (bd : V.mem b D) (qd : V.mem q D)
     (Z₀d : V.mem Z₀ D) :
    everyOccurrence V T t (V.app i δ) (V.app i K) (V.app i L) (V.app i c) (V.app i b) (V.app i q) (V.app i Z₀) := by
  have law : everyOccurrence V T (V.app i ∘ t)
      (V.app i δ) (V.app i K) (V.app i L) (V.app i c) (V.app i b) (V.app i q) (V.app i Z₀) :=
    ((innerEmbedding.ofFull e a b₁).read (everyOccurrence.ticket V)
      (push δ (push K (push L (push c (push b (push q (push Z₀ t)))))))
      (by
        rintro (_|_|_|_|_|_|_|n)
        · exact δd
        · exact Kd
        · exact Ld
        · exact cd
        · exact bd
        · exact qd
        · exact Z₀d
        exact g n)).mp r
  rwa [show V.app i ∘ t = t from funext fix] at law

end IU13B2.Dyadic.InternalTree.Loom
