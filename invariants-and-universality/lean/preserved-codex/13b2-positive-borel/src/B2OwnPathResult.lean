import B2OwnPathMap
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

theorem chosenStep.result
    (st : chosenStep a₂ D X j θ n x y R m ν p ℓ B k g₁ w w₁ e E X₂ j₂ μ Y)
    (h₁ : pathNow a₂ D J X j θ n x y M₁ J₁ R) (s₁ : arenaSetup a₂ D i J K F A f)
    (m₀ : V.mem m (V.app j (V.app a₀.H δ))) (tag : moveTag V m ν p ℓ v N)
    (lw : V.mem ℓ V.omega) (hit : policyIssue V (V.app j f) n x y M₁ J₁ m)
    (input : inkStep V n x x₁) :
    let M₂ := recordAdd V (V.app E M₁) n (V.app E m)
    let J₂ := recordAdd V (V.app E J₁) n (V.ordered μ Y)
    let R₂ := recordAdd V R n (historyRow V B k g₁ w₁ ℓ)
    ∃ y₁, inkStep V n y y₁ ∧ pathNow a₂ D J X₂ j₂ (V.app E ν) (V.succ n) x₁ y₁ M₂ J₂ R₂ ∧
      finiteRun V (V.app j₂ (V.app a₀.H δ)) (V.app j₂ a₂.T) (V.app j₂ a₂.E) (V.app j₂ f)
        (V.app E (boardPoint V V.empty n x y M₁ J₁))
        (boardPoint V V.empty (V.succ n) x₁ y₁ M₂ J₂) := by
  obtain ⟨y₁,b,c,g⟩ := s₁.move h₁.cut.path h₁.state m₀ hit st.cut.path st.back.arrow st.path st.answer input
  obtain ⟨m',q',mc,qc,t,l⟩ := st.mapping h₁ s₁ m₀ tag lw
  obtain ⟨r,j₀,k₀⟩ := historyRow.grow h₁.rows (historyRow V B k g₁ w₁ ℓ)
  refine ⟨y₁,b,⟨st.cut,c,⟨?_,?_⟩,r,?_⟩,g⟩
  · intro a
    exact (V.laws.empty_spec _ (a ▸ at_top V n)).elim
  · intro a w v
    obtain rfl := V.succ_inj h₁.state.time w v
    rw [recordAdd.last m' mc,l]
  intro j₀' r'
  rcases (V.mem_succ _ _).mp r' with a|rfl
  · rw [k₀ _ a,recordAdd.keep m' mc a,recordAdd.keep q' qc a]
    exact st.before h₁ s₁ _ a
  rw [recordAdd.last m' mc,recordAdd.last q' qc]
  exact ⟨_,_,_,_,_,_,_,j₀,lw,t,rfl,st.held⟩

end IU13B2.Dyadic.InternalTree.Loom
