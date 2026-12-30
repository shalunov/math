import B2OwnFormulaSpace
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

theorem arenaSetup.space (r : arenaSetup a₂ D i J K F A f) (d : turnRoom V D Z) :
    ∃ X, deskSpace a₂ D J Z X := by
  obtain ⟨X,h⟩ := V.cut Z (push V.omega (push V.empty (push D (push δ (push a₂.κ (push a₂.ρ (push (V.app a₀.H a₂.ρ) (push a₂.L (push a₂.j (push a₂.W₁ (push a₂.Z₁ (push (V.app a₀.H δ) (push J (push a₂.d (V.env Z)))))))))))))))
    (fun s => deskValid V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 0))
    (by apply deskValid.form)
  change ∀ b, V.mem b X ↔ V.mem b Z ∧ deskValid V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.L a₂.j a₂.W₁ a₂.Z₁ (V.app a₀.H δ) J a₂.d Z b at h
  refine ⟨X,fun q => ?_⟩
  rw [h,deskValid.read r]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨s,v,g,y,rfl⟩ := h
  exact d.pair _ _ (turnState.fits g r d) y

end IU13B2.Dyadic.InternalTree.Loom
