import B2CarriedGate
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


def resumesAt (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj)
    (X ξ K f j μ Y c b : V.obj) :=
  ∀ m, V.mem m D →
  ∀ ν, V.mem ν D →
  ∀ p, V.mem p D →
  ∀ k, V.mem k D →
  ∀ n, V.mem n D →
  ∀ u, V.mem u D →
  ∀ v, V.mem v D →
  ∀ N, V.mem N D →
  ∀ χ, V.mem χ D →
  ∀ z, V.mem z D →
  V.mem χ μ → V.atPair Y b z → letterRequest V D t c m ν p k n u v N χ z →
    reachedWord V D X ξ K f j m k u v

theorem resumesAt.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => resumesAt V D (fun n => s (n+9))
      (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8)) := by
  unfold resumesAt
  iterate 10 apply relativeTicket.each
  apply relativeTicket.imp
  · apply relativeTicket.mem
  apply relativeTicket.imp
  · apply relativeTicket.atPair
  apply relativeTicket.imp
  · exact letterRequest.ticket V (fun n => n+19) 17 9 8 7 6 5 4 3 2 1 0
  apply reachedWord.ticket

theorem resumesAt.shift (r : resumesAt V D t X ξ K f j μ Y c b)
    (e : Elementary V D T i) (a : V.isTrans D) (b₁ : V.isTrans T)
    (g : ∀ n, V.mem (t n) D) (fix : ∀ n, V.app i (t n) = t n)
    (X₀ : V.mem X D) (ξ₀ : V.mem ξ D) (K₀ : V.mem K D)
     (f₀ : V.mem f D) (j₀ : V.mem j D) (μ₀ : V.mem μ D)
     (Y₀ : V.mem Y D) (c₀ : V.mem c D) (b₀ : V.mem b D) :
    resumesAt V T t (V.app i X) (V.app i ξ) (V.app i K) (V.app i f) (V.app i j) (V.app i μ) (V.app i Y) (V.app i c) (V.app i b) := by
  have law : resumesAt V T (V.app i ∘ t)
      (V.app i X) (V.app i ξ) (V.app i K) (V.app i f) (V.app i j) (V.app i μ) (V.app i Y) (V.app i c) (V.app i b) :=
    ((innerEmbedding.ofFull e a b₁).read (resumesAt.ticket V)
      (push X (push ξ (push K (push f (push j (push μ (push Y (push c (push b t)))))))))
      (by
        rintro (_|_|_|_|_|_|_|_|_|n)
        · exact X₀
        · exact ξ₀
        · exact K₀
        · exact f₀
        · exact j₀
        · exact μ₀
        · exact Y₀
        · exact c₀
        · exact b₀
        exact g n)).mp r
  rwa [show V.app i ∘ t = t from funext fix] at law

end IU13B2.Dyadic.InternalTree.Loom
