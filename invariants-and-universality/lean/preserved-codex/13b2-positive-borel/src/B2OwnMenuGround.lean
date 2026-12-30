import B2OwnMenuMake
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


variable {D₀ D₁ S₁ S₂ : V.obj}

def startRule (V : ZFCModel.{0}) (D o δ ρ K j q Z₀ S₁ : V.obj) :=
  ∀ m, V.mem m S₁ →
    ∃ μ, V.mem μ δ ∧ V.mem ρ μ ∧
    ∃ N, V.mem N D ∧ ∃ a, V.mem a D ∧ ∃ b, V.mem b D ∧ ∃ t, V.mem t D ∧ ∃ h, V.mem h D ∧
    m = V.ordered μ a ∧ a = V.ordered b N ∧ b = V.ordered o t ∧
    t = V.ordered o o ∧ h = V.ordered o m ∧ V.atPair N q Z₀ ∧ V.atPair K h j

theorem startRule.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => startRule V D (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)) := by
  unfold startRule
  repeat' first | apply relativeTicket.atPair | apply relativeTicket.inside |
    apply relativeTicket.some | apply relativeTicket.hit | apply relativeTicket.both |
    apply relativeTicket.pair | apply relativeTicket.mem

theorem letterMenu.start (h : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂) (a : V.isTrans D) (kd : V.mem K D) :
    startRule V D V.empty δ ρ K j q Z₀ S₁ := by
  intro m ms
  obtain ⟨_,μ,N,x,y,t,b,e,w,g,k,r,z,u,v,s⟩ := (h.first _).mp ms
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y a
  have hx := (split (a _ kd _ s)).1
  have md := (split (r ▸ hx : V.mem (V.ordered V.empty m) D)).2
  have xd := (split (e ▸ md : V.mem (V.ordered μ x) D)).2
  have y₁ := split (w ▸ xd : V.mem (V.ordered y N) D)
  have td := (split (g ▸ y₁.1 : V.mem (V.ordered V.empty t) D)).2
  exact ⟨μ,u,z,N,y₁.2,x,xd,y,y₁.1,t,td,b,hx,e,w,g,k,r,v,s⟩

end IU13B2.Dyadic.InternalTree.Loom
