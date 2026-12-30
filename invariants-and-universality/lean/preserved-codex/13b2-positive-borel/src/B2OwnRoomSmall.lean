import B2OwnRoomJoin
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



def smallInside (V : ZFCModel.{0}) (D P o : V.obj) :=
  ∀ b, V.mem b D → V.sub b P → ∀ f, V.mem f D → V.Map f b o →
    (∀ x, V.mem x b → ∀ y, V.mem y b → ∀ j, V.atPair f x j → V.atPair f y j → x = y) → V.mem b P

theorem smallInside.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => smallInside V D (s 0) (s 1)) := by
  unfold smallInside
  repeat' first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.eq |
    apply relativeTicket.eachValue | apply relativeTicket.inside | apply relativeTicket.each |
    apply relativeTicket.atPair | apply relativeTicket.mem | apply relativeTicket.imp

theorem smallInside.iff (h : chartSmall V D) (o : V.mem V.omega D)
    (t : V.isTrans D) (u : V.mem P D) :
    smallInside V D P V.omega ↔ chartSmall V P := by
  constructor
  · intro r b m v
    have l : V.sub b D := fun _ a => t _ u _ (v _ a)
    have y := h b m l
    obtain ⟨f,s,j⟩ := m
    exact r b y v f (h.map ⟨f,s,j⟩ l s (t _ o)) s
      (fun _ a _ c _ e d => j _ _ a c ((map_at s e).trans (map_at s d).symm))
  intro r b _ v f _ s j
  apply r _ ⟨f,s,?_⟩ v
  intro x y a c e
  exact j _ a _ c _ ((s.2 _ a).2) (e.symm ▸ (s.2 _ c).2)

theorem upperPath.lists (p : upperPath V D T i δ H) (l : chartLists V D) : chartLists V T :=
  chartBase.lists ⟨l.omega,p.root.smallRoster.small l,l.insert,l.ranges⟩ p.source p.target p.arrow

theorem upperPath.small (p : upperPath V D T i δ H) (l : chartLists V D)
    (m : V.mem P D) (u : chartSmall V P) : chartSmall V (V.app i P) := by
  have q := p.lists l
  have z := (smallInside.iff (p.root.smallRoster.small l) l.omega p.source m).mpr u
  have e := innerEmbedding.ofFull p.arrow p.source p.target
  have j := (e.read (smallInside.ticket V) (push P (V.env V.omega))
    (by rintro (_|n); exact m; exact l.omega)).mp z
  change smallInside V T (V.app i P) (V.app i V.omega) at j
  rw [(actual_selected_omega_fixed p.arrow p.source p.target l.omega).1] at j
  exact (smallInside.iff (p.closed.small q) q.omega p.target (p.arrow.1.2 _ m).1).mp j

end IU13B2.Dyadic.InternalTree.Loom
