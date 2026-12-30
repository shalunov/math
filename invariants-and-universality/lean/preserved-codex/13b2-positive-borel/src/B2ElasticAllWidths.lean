import B2ElasticSupply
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


def stretches (V : ZFCModel.{0}) (D δ o μ Y c χ z : V.obj) :=
  ∀ σ, V.mem σ δ → widthGuard V D o σ →
  ∀ ρ, V.mem ρ δ → V.mem σ ρ → widthGuard V D o ρ →
  ∀ w, V.mem w σ → V.mem μ w → V.mem χ w → widthGuard V D o w →
  ∀ A, V.mem A D → stageLevel V D σ A → V.mem Y A →
  ∀ E, V.mem E D → stageLevel V D ρ E → testedOffer V E o A μ w Y c z

theorem stretches.ticket (V : ZFCModel.{0}) (d o m y c h z : Nat) :
    relativeTicket V (fun D s => stretches V D (s d) (s o) (s m) (s y) (s c) (s h) (s z)) := by
  unfold stretches
  repeat' first | apply testedOffer.bounded | apply stageLevel.ticket | apply widthGuard.ticket |
    apply relativeTicket.mem | apply relativeTicket.imp |
    apply relativeTicket.inside | apply relativeTicket.each

theorem bendsAt.allWidths
    (bend : bendsAt V B (sharpTag V) α X δ μ V.omega c)
    (read : ∀ y, V.Map y V.omega (V.app H μ) →
      (V.atPair Y c y ↔ rawNext V B (sharpTag V) α X δ y))
    (l : Inaccessible V δ) (s : levels V δ H) (u₀ : V.sub (V.app H δ) B)
    (cm : V.Map z V.omega (V.app H χ)) (good : rawNext V B (sharpTag V) α X δ z)
    (u : V.sub (V.app H δ) D) (t : V.isTrans D) :
    stretches V D δ V.omega μ Y c χ z := by
  intro σ sd gs ρ rd sr gr w ws mw cw gw A _ a sm E _ b
  have large {ν} (r : V.mem ν δ) (g : widthGuard V D V.omega ν) :=
    widthGuard.up l s (ord_mem l.1.1 r) (s.ordinals l.1.1 (at_top _ _) _ r) (g.narrow u)
  obtain rfl := a.agrees t (fun _ h => u _ (s.mono l.1.1 (at_top _ _) sd _ h)) s l.1.1 sd
  obtain rfl := b.agrees t (fun _ h => u _ (s.mono l.1.1 (at_top _ _) rd _ h)) s l.1.1 rd
  exact bend.supply read l s u₀ cm good (large sd gs) (large rd gr)
    rd sr (large (l.1.1.1 _ sd _ ws) gw) ws mw cw sm

end IU13B2.Dyadic.InternalTree.Loom
