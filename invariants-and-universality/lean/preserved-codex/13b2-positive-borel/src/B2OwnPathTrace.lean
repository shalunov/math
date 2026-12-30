import B2OwnPathRoutes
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
variable (h₅ : turnLine a₂ D i J f x y a₄ b₅) (c₅ : turnCodes V a₄ b₅)
variable (r₅ : roundClock V Δ Z H)
variable (l₅ : ∀ n, V.mem n V.omega → (V.mem n Δ ↔ (b₅ n).l ≠ V.empty))
variable (e₅ : clockIndex V b₅ Δ Z H D₀)
variable (l₀ : ∀ n, V.mem n V.omega → V.app L₀ n = (a₄ n).X)
variable (l₁ : ∀ n, V.mem n V.omega → V.app L₁ n = (b₅ n).B)
variable (e₀ : ∀ n, V.mem n V.omega → V.app E₀ n = (b₅ n).e)
variable (e₁ : ∀ n, V.mem n V.omega → V.app E₁ n = (b₅ n).E)
variable (room₀ : arenaSetup a₂ D i J K F A f)
variable (route₀ : ∀ n, V.mem n V.omega → V.app R₀ n = (a₄ n).j)
variable (d₀ : V.Map d V.omega V.omega) (dl : ∀ n, V.mem n V.omega → V.app d n = (b₅ n).l)

include h₅ c₅ l₅ e₅ e₀ e₁ route₀ d₀ dl in
theorem turnLine.turns :
    ∃ A₁ B, paddedTurns V Δ H D₀ E₀ E₁ R₀ (V.app a₀.H δ) a₂.T a₂.E
      (boardStart V) f A₁ B d ∧ ∀ n, V.mem n V.omega → V.app B n = (b₅ n).g := by
  obtain ⟨A₁,_,v,q⟩ := c₅.state
  obtain ⟨B,_,a,b⟩ := c₅.word
  refine ⟨_,_,⟨⟨_,v⟩,⟨_,a⟩,d₀,?_,?_,?_⟩,b⟩
  · rw [q _ V.laws.infinity.1.1]
    change (a₄ V.empty).position = _
    rw [h₅.origin]
    rfl
  · intro n w
    have u := V.laws.infinity.1.2 _ w
    rw [route₀ _ u,e₁ _ w,q _ w,q _ u]
    exact (h₅.action _ w).trace
  intro n j w g k _
  have z := V.omega_ord.1 _ w _ k.1
  rw [dl _ z,dl _ w,e₀ _ w,b _ z,b _ w,(e₅.2.2 _ w g _).mp k]
  have h := h₅.outward w ((l₅ _ w).mp g)
  exact ⟨h.2.2.1,h.2.2.2.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
