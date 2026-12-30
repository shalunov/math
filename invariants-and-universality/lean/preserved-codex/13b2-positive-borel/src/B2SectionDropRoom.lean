import B2SectionGraphCarrier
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


def guardLimit (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ θ, V.mem θ X → V.Ordinal θ → widthGuard V X w θ →
    ∀ a, V.mem a θ → ∃ b, V.mem b θ ∧ V.mem a b

theorem guardLimit.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X s => guardLimit V X (s 0)) := by
  unfold guardLimit
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply widthGuard.ticket | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.imp | apply relativeTicket.mem

theorem guardLimit.bounded (V : ZFCModel.{0}) (d w : Nat) :
    relativeTicket V (fun _ s => guardLimit V (s d) (s w)) := by
  unfold guardLimit
  apply relativeTicket.inside
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply widthGuard.bounded | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.imp | apply relativeTicket.mem

theorem guardLimit.regular (h : Inaccessible V κ) (v : levels V κ H)
    (r : rowLimit V θ W) (sub : V.sub (V.app W θ) (V.app H κ)) :
    guardLimit V (V.app W θ) V.omega := by
  intro η m o g a z
  have c := widthGuard.up h v o (sub _ m) (widthGuard.enlarge r m g _)
  exact ⟨_,inaccessible_no_last_rank c _ z,(V.mem_succ _ _).mpr (.inr rfl)⟩

end IU13B2.Dyadic.InternalTree.Loom
