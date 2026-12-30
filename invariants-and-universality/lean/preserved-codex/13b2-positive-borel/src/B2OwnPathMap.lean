import B2OwnPathSave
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

theorem chosenStep.mapping
    (st : chosenStep a₂ D X j θ n x y R m ν p ℓ B k g₁ w w₁ e E X₂ j₂ μ Y)
    (h₁ : pathNow a₂ D J X j θ n x y M₁ J₁ R) (s₁ : arenaSetup a₂ D i J K F A f)
    (m₀ : V.mem m (V.app j (V.app a₀.H δ))) (tag : moveTag V m ν p ℓ v N)
    (lw : V.mem ℓ V.omega) :
    let P := V.app j₂ (V.app a₀.H δ)
    V.Map (V.app E M₁) n P ∧ V.Map (V.app E J₁) n P ∧ V.mem (V.app E m) P ∧
    V.mem (V.ordered μ Y) P ∧ rowTag V (V.app E m) ℓ ∧
      V.app (V.app j₂ a₂.d) (V.app E m) = V.app E ν := by
  have h := h₁.cut.path
  have u := st.cut.path
  have a := st.back.arrow
  have l := h.arrow.1.2 _ s₁.plan.positions
  have c := h₁.state
  have r := (h.lists s₁.data.charts).omega
  have mp := (a.mem_iff (h.target _ l.1 _ m₀) l.1).mpr m₀
  have rl := tag.image a h.target u.target (h.target _ l.1 _ m₀)
  rw [(actual_selected_omega_fixed a h.target u.target r).2 _ lw] at rl
  have cm := (boardCore.image a h.target u.target r l.1 (h.arrow.1.2 _ s₁.plan.region).1 c).2
  rw [← st.path _ s₁.plan.positions] at mp cm
  have b := s₁.bounds u
  have rp := (sharp_ambient_ordered_mem_fields (s₁.board u).tr (b.1 _ st.answer)).2
  refine ⟨cm.issues,cm.answers,mp,rp,⟨_,_,_,_,rl⟩,?_⟩
  unfold moveTag at rl
  rw [rl] at mp ⊢
  exact b.2.2 _ _ st.inside mp

end IU13B2.Dyadic.InternalTree.Loom
