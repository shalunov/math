import B2FixedTreeGenerators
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

theorem fixedGenerators.move (p : fixedGenerators V X V.empty) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (w : V.mem V.omega X) :
    fixedGenerators V Y V.empty := by
  have t : relativeTicket V (fun X s => fixedGenerators V X (s 0)) := by
    unfold fixedGenerators
    repeat' first | apply relativeTicket.map | apply relativeTicket.both | apply relativeTicket.each |
      apply relativeTicket.some | apply relativeTicket.inside | apply relativeTicket.eachEdge |
      apply relativeTicket.imp | apply relativeTicket.outExists | apply relativeTicket.atPair
  have d := a _ w _ V.laws.infinity.1.1
  have u : fixedGenerators V Y (V.app j V.empty) :=
    (t.move (s:=fun _ => V.empty) e a b 1 d (fun _ _ => d)).mp p
  rwa [(actual_selected_omega_fixed e a b w).2 _ V.laws.infinity.1.1] at u

end IU13B2.Dyadic.InternalTree.Loom
