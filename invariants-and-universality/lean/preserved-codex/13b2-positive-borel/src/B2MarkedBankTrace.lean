import B2MarkedBankWindow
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


theorem bookAhead.windowTest
    (h : bookAhead G a₀ d X τ W A j i L f β P R c Z U)
    (o : Inaccessible V δ) (s : Inaccessible V σ) (y : V.mem σ δ)
    (p : windowOn V R (V.app a₀.H σ) B)
    (e : Elementary V D T j') (a : V.isTrans D) (b : V.isTrans T)
    (u : V.mem R D) (v : V.mem B D) (g : V.mem σ D)
    (r : V.atPair (V.app j' R) χ z) (q : V.mem χ (V.app j' σ)) :
    V.atPair (V.app j' B) χ z := by
  have t : relativeTicket V (fun _ s => ∀ ν x, V.atPair (s 0) ν x →
      V.mem ν (s 1) → V.atPair (s 2) ν x) := by
    apply relativeTicket.eachEdge
    exact (relativeTicket.mem V 1 3).imp (relativeTicket.atPair V 4 1 0)
  have m := (innerEmbedding.ofFull e a b).read t (push R (push σ (V.env B)))
    (by rintro (_|_|_); exact u; exact g; exact v)
  exact m.mp (fun _ _ entry lt => (p _).mpr ⟨h.inside o s y lt entry,entry⟩) _ _ r q

theorem bookAhead.localOffers
    (h : bookAhead G a₀ d X τ W A j i L f β P R c Z U)
    (l : Inaccessible V δ) (a : Inaccessible V σ) (b : Inaccessible V ρ)
    (sd : V.mem σ δ) (rd : V.mem ρ δ) (sr : V.mem σ ρ)
    (p : windowOn V R (V.app a₀.H σ) R') (q : windowOn V U (V.app a₀.H σ) U') :
    offersIn V (V.app a₀.H ρ) V.omega (V.app a₀.H σ) U' R' c σ := by
  intro μ Y acc iy w ws mw large χ z n cw
  exact h.present l a b sd rd sr ((q _).mp acc).2 iy ws mw large ((p _).mp n).2 cw

end IU13B2.Dyadic.InternalTree.Loom
