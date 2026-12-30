import B2MarkedBankPresent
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


def offersIn (V : ZFCModel.{0}) (X o Q U R c ν : V.obj) :=
  ∀ μ Y, V.atPair U μ Y → V.mem Y Q →
    ∀ w, V.mem w ν → V.mem μ w → widthGuard V X o w →
      ∀ χ z, V.atPair R χ z → V.mem χ w → testedOffer V X o Q μ w Y c z

theorem offersIn.move (e : Elementary V X T j) (a : V.isTrans X) (b : V.isTrans T)
    (q : V.mem Q X) (u : V.mem U X) (r : V.mem R X) (g : V.mem c X)
    (n : V.mem ν X) (o : V.mem V.omega X) (p : offersIn V X V.omega Q U R c ν) :
    offersIn V T V.omega (V.app j Q) (V.app j U) (V.app j R) (V.app j c) (V.app j ν) := by
  have f₁ : relativeTicket V (fun X s => offersIn V X (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) := by
    unfold offersIn
    repeat' first | apply testedOffer.ticket | apply widthGuard.ticket | apply relativeTicket.eachEdge |
      apply relativeTicket.inside | apply relativeTicket.imp | apply relativeTicket.mem
  have law : offersIn V T (V.app j V.omega) (V.app j Q) (V.app j U) (V.app j R)
      (V.app j c) (V.app j ν) :=
    ((innerEmbedding.ofFull e a b).read f₁
      (push V.omega (push Q (push U (push R (push c (V.env ν))))))
      (by rintro (_|_|_|_|_|i); exact o; exact q; exact u; exact r; exact g; exact n)).mp p
  rwa [(actual_selected_omega_fixed e a b o).1] at law

end IU13B2.Dyadic.InternalTree.Loom
