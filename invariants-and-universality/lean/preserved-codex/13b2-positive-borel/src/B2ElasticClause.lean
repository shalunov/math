import B2ElasticUnrestricted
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


/-- The uniform positive test uses no truth set for the surrounding
    carrier. Only one fixed formula is tested at arbitrary arguments. -/
def bendsAt (V : ZFCModel.{0}) (B : V.obj) (t : Nat → V.obj) (α X δ μ o c : V.obj) :=
  ∀ σ, V.mem σ δ → widthGuard V B o σ →
  ∀ ρ, V.mem ρ δ → V.mem σ ρ → widthGuard V B o ρ →
  ∀ w, V.mem w σ → V.mem μ w → widthGuard V B o w →
  ∀ χ, V.mem χ w →
  ∀ A, V.mem A B → stageLevel V B σ A →
  ∀ E, V.mem E B → stageLevel V B ρ E →
  ∀ D, V.mem D B → stageLevel V B μ D →
  ∀ C, V.mem C B → stageLevel V B χ C →
  ∀ z, V.mem z B → V.Map z o C → rawNext V B t α X δ z →
  ∀ Y, V.mem Y A →
    (∀ y, V.mem y B → V.Map y o D → rawNext V B t α X δ y → V.atPair Y c y) →
    testedOffer V E o A μ w Y c z

theorem bendsAt.ticket (V : ZFCModel.{0}) (e : Nat → Nat) (a x d m o c : Nat) :
    relativeTicket V (fun B s => bendsAt V B (s ∘ e) (s a) (s x) (s d) (s m) (s o) (s c)) := by
  unfold bendsAt
  repeat' first | apply testedOffer.bounded | apply stageLevel.ticket | apply widthGuard.ticket |
    apply relativeTicket.mem | apply relativeTicket.map | apply relativeTicket.imp |
    apply relativeTicket.atPair | apply relativeTicket.inside | apply relativeTicket.each
  · exact rawNext.ticket V (fun i => e i + 9) (a+9) (x+9) (d+9) 0
  exact rawNext.ticket V (fun i => e i + 11) (a+11) (x+11) (d+11) 0

end IU13B2.Dyadic.InternalTree.Loom
