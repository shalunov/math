import B2OwnPathChoose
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

variable {p₂ k₂ u₂ v₂ N₂ m₂ B₂ R₄ H₂ g₁ g₂ j₂ C₂ E₂ W₂ W₃ : V.obj}

variable {w₁ : V.obj}
variable {h₁ : pathNow a₂ D J X j θ n x y M₁ J₁ R}
variable {st : chosenStep a₂ D X j θ n x y R m ν p ℓ B k g₁ w w₁ e E X₂ j₂ μ Y}

theorem chosenStep.before
    (st : chosenStep a₂ D X j θ n x y R m ν p ℓ B k g₁ w w₁ e E X₂ j₂ μ Y)
    (h₁ : pathNow a₂ D J X j θ n x y M₁ J₁ R) (s₁ : arenaSetup a₂ D i J K F A f) :
    oldReplies a₂ D X₂ (V.app E ν) n (V.app E M₁) (V.app E J₁) R := by
  have h := h₁.cut.path
  have u := st.cut.path
  have a := st.back.arrow
  have el := innerEmbedding.ofFull a h.target u.target
  have tr := h.target
  have c := h₁.state
  have z := tr _ (h.arrow.1.2 _ s₁.plan.region).1 _ c.valid
  obtain ⟨_,t,_,_,b,q⟩ := boardPoint.parts tr z
  have l := (h.arrow.1.2 _ s₁.plan.positions).1
  have r := (actual_selected_omega_fixed a tr u.target (h.lists s₁.data.charts).omega).2
  intro i₀ ht
  obtain ⟨B₀,k₀,g₀,w₀,t₀,μ₀,Y₀,d,r₀,⟨_,_,_,_,tag⟩,p₀,prior⟩ := h₁.prior _ ht
  obtain ⟨eq,keep⟩ := st.save _ _ _ _ _ _ prior
  have m₀ := tag.image a tr u.target (tr _ l _ (c.issues.2 _ ht).1)
  rw [r _ r₀] at m₀
  have j₀ := el.entry t l q c.answers ht
  have i₁ := el.entry t l b c.issues ht
  rw [r _ (V.omega_ord.1 _ c.time _ ht),p₀,eq] at j₀
  rw [r _ (V.omega_ord.1 _ c.time _ ht)] at i₁
  exact ⟨B₀,k₀,g₀,w₀,t₀,μ₀,Y₀,d,r₀,⟨_,_,_,_,i₁.symm ▸ m₀⟩,j₀,keep⟩

end IU13B2.Dyadic.InternalTree.Loom
