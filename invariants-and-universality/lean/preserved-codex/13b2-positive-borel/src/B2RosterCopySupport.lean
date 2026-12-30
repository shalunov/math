import B2WidthActual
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


theorem omegaRosterClosed.small (h : omegaRosterClosed V X) (l : chartLists V X) : chartSmall V X := by
  apply chartSmall.fromBelow (κ:=V.succ V.omega) l.ranges l.trans _
    ((V.mem_succ _ _).mpr (.inr rfl)) l.omega
  intro D d y m
  rcases (V.mem_succ _ _).mp d with b|rfl
  · exact l.tuple b m
  exact h _ m

def chartPastes (V : ZFCModel.{0}) (D B u f : V.obj) :=
  ∃ s, V.mem s B ∧ V.Map s D B ∧ ∀ x, V.mem x D →
    ∃ a, V.atPair f x a ∧ ∃ b, V.atPair u a b ∧ V.atPair s x b

theorem chartPastes.ticket (V : ZFCModel.{0}) (d b u f : Nat) :
    relativeTicket V (fun _ s => chartPastes V (s d) (s b) (s u) (s f)) := by
  unfold chartPastes
  repeat' first | apply relativeTicket.hit | apply relativeTicket.map |
    apply relativeTicket.both | apply relativeTicket.inside |
    apply relativeTicket.output | apply relativeTicket.atPair

theorem chartPastes.unique {f₁ : V.obj} (h : chartPastes V D B u f) (a : V.Map f D A)
    (b : V.Map u X Y) (q : V.Map f₁ D B)
    (g : ∀ x, V.mem x D → V.atPair u (V.app f x) (V.app f₁ x)) : V.mem f₁ B := by
  obtain ⟨s,m,t,r⟩ := h
  suffices s = f₁ from this ▸ m
  refine V.map_ext t q ?_
  intro x v
  obtain ⟨a₁,p,b₁,r₁,w⟩ := r _ v
  rw [← map_at a p] at r₁
  exact (map_at t w).trans ((map_at b r₁).symm.trans (map_at b (g _ v)))

end IU13B2.Dyadic.InternalTree.Loom
