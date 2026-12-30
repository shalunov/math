import B2OwnPathTrace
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

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

theorem turnLine.section (h : turnLine a₂ D i J f x y a₄ b₅) (c : turnCodes V a₄ b₅)
    (s₁ : arenaSetup a₂ D i J K F A f) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V a₂.X x y) := by
  obtain ⟨Δ,Z,O,d,r,v,t,l⟩ := h.clock c
  obtain ⟨D₀,p⟩ := h.parents c r l
  obtain ⟨L₀,L₁,E₀,E₁,W₀,W₁,U,U₁,Ω,w,m,n,e,k⟩ := h.widths c l p
  obtain ⟨R₀,R₁,q,u,g⟩ := h.routes c l p m n e k s₁
  obtain ⟨A₁,B,y₀,b⟩ := h.turns c l p e k u v t
  obtain ⟨χ,H,K₀,Y,η,h₀,kh,eq⟩ := s₁.room
  have z : V.app L₀ V.empty = D := by rw [m _ V.laws.infinity.1.1,h.origin];rfl
  have y₁ := s₁.plan
  rw [eq] at y₁
  refine widthRounds.treeOn h₀ kh w r (z.trans eq) y₁ q y₀ (a₂.contest.base x y) ?_
  intro n j a
  rw [b _ j,g _ j,t _ j]
  exact h.projects s₁ j ((l _ j).mp a)

theorem turnLine.noLoss (h : turnLine a₂ D i J f x y a₄ b₅) (c : turnCodes V a₄ b₅)
    (s₁ : arenaSetup a₂ D i J K F A f) :
    ordinalProjection V ξ a₂.X x y :=
  sectionLevels.passes.mp ((h.section c s₁).pass (scaleRequests.answer V))

end IU13B2.Dyadic.InternalTree.Loom
