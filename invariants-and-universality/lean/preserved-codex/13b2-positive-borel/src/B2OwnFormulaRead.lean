import B2OwnFormulaSeat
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

theorem deskLink.read (r : arenaSetup a₂ D i J K F A f)
    (a : turnState.live a₂ D J s₂) (v : turnState.live a₂ D J s₃) :
    deskLink V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.X ξ a₂.K a₂.j (V.app a₀.H δ) a₂.T a₂.E f s₂ s₃ b₂ ↔
    turnLink a₂ D f s₂ s₃ b₂ := by
  have i₀ := (pathNow.cut a).path
  have i₁ := (pathNow.cut v).path
  have pos : V.mem s₂.position s₂.X :=
    i₀.target _ (i₀.arrow.1.2 _ r.plan.region).1 _ (pathNow.state a).valid
  unfold deskLink
  rw [deskStep.read,deskPin.read r.pin]
  simp only [deskRow.read,deskPosition.read,deskInk.read]
  constructor
  · rintro ⟨p,q,⟨m,h⟩,j,_,_,_,rfl,rfl,rfl,⟨t,x,y,b,l,z,g,u⟩,k⟩
    exact ⟨t,x,y,b,l,z,g,u,⟨m,(deskMark.read r a q.path.arrow.1).mp h⟩,p,q,
      (deskRoute.read i₀.arrow.1 p.arrow.1 i₁.arrow.1).mp j,
      (deskTrace.read i₁.arrow.1 p.arrow.1 r.plan.positions r.plan.turns r.plan.edges
        r.plan.policy pos).mp k⟩
  intro h
  obtain ⟨m,k⟩ := h.mark
  exact ⟨h.back,h.side,⟨m,(deskMark.read r a h.side.path.arrow.1).mpr k⟩,
    (deskRoute.read i₀.arrow.1 h.back.arrow.1 i₁.arrow.1).mpr h.route,
    _,_,_,rfl,rfl,rfl,⟨h.time,h.input,h.output,h.foot,h.length,h.visible,h.first,h.low⟩,
    (deskTrace.read i₁.arrow.1 h.back.arrow.1 r.plan.positions r.plan.turns r.plan.edges
      r.plan.policy pos).mpr h.trace⟩

end IU13B2.Dyadic.InternalTree.Loom
