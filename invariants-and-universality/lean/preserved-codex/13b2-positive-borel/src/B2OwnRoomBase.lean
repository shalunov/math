import B2OwnRoomSmall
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



def localBase (V : ZFCModel.{0}) (P o : V.obj) :=
  (∀ b, V.mem b P → V.sub b P) ∧ V.mem o P ∧ chartInsert V P ∧
    ∀ u, V.mem u P → ∃ r, V.mem r P ∧
      ∀ y, V.mem y P → (V.mem y r ↔ ∃ k, V.mem k P ∧ V.atPair u k y)

theorem localBase.iff :
    localBase V P a ↔ V.isTrans P ∧ V.mem a P ∧ chartInsert V P ∧ chartRanges V P := by
  constructor
  · rintro ⟨t,m,p,q⟩
    refine ⟨t,m,p,fun u g => ?_⟩
    obtain ⟨r,w,h⟩ := q _ g
    exact ⟨r,w,fun y v => (h _ v).trans (exists_congr fun _ =>
      and_congr_right fun k => (graphIn_iff t g k v).symm)⟩
  rintro ⟨t,m,p,q⟩
  refine ⟨t,m,p,fun u g => ?_⟩
  obtain ⟨r,w,h⟩ := q _ g
  exact ⟨r,w,fun y v => (h _ v).trans (exists_congr fun _ =>
    and_congr_right fun k => graphIn_iff t g k v)⟩

theorem localBase.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun _ s => localBase V (s 0) (s 1)) := by
  unfold localBase chartInsert
  repeat' first | apply relativeTicket.sub | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.both | apply relativeTicket.atPair | apply relativeTicket.mem |
    apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.eq

theorem upperPath.base (p : upperPath V D T i δ H) (l : chartLists V D)
    (m : V.mem P D) (v : V.isTrans P) (u : chartBase V P) :
    V.isTrans (V.app i P) ∧ chartBase V (V.app i P) := by
  have z := (localBase.iff (a:=V.omega)).mpr ⟨v,u.omega,u.insert,u.ranges⟩
  have e := innerEmbedding.ofFull p.arrow p.source p.target
  have j := (e.read (localBase.ticket V) (push P (V.env V.omega))
    (by rintro (_|n); exact m; exact l.omega)).mp z
  change localBase V (V.app i P) (V.app i V.omega) at j
  rw [(actual_selected_omega_fixed p.arrow p.source p.target l.omega).1] at j
  obtain ⟨h,w,a,b⟩ := localBase.iff.mp j
  exact ⟨h,w,p.small l m u.small,a,b⟩

end IU13B2.Dyadic.InternalTree.Loom
