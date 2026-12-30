import B2SectionEdgeStage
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


theorem stageLevel.reflectGuard (h : stageLevel V X α A)
    (o : V.Ordinal α) (t₁ : V.isTrans X) (u : V.mem α X)
    (l : ∀ k, V.mem k α → ∃ b, V.mem b α ∧ V.mem k b)
    (m : V.mem ℓ α) (t₂ : V.Ordinal ℓ)
    (a : V.sub A Y) (w : widthGuard V Y V.omega ℓ) :
    widthGuard V X V.omega ℓ := by
  obtain ⟨sets,graphs⟩ := h.widthRows o t₁ u l m
  refine ⟨w.1,?_⟩
  intro k s₁
  have r := w.2 _ s₁
  constructor
  · intro f y g
    apply r.1 _ (a _ (graphs f y _)) g
    intro z q
    obtain ⟨x,xk,rfl⟩ := g.1 _ q
    exact ⟨_,_,rfl,t₂.1 _ (t₂.1 _ s₁ _ xk),t₂.1 _ (g.2 _ xk).1⟩
  intro P y s₂ p q g
  have t₃ (z) (s₀ : V.mem z P) : V.sub z ℓ := fun _ v => t₂.1 _ s₁ _ (s₂ _ s₀ _ v)
  apply r.2 _ (a _ (sets _ y t₃)) s₂ _ (a _ (graphs p q _)) g
  intro z t
  obtain ⟨x,xk,rfl⟩ := g.1 _ t
  exact ⟨_,_,rfl,t₂.1 _ xk,t₃ _ (g.2 _ xk).1⟩

end IU13B2.Dyadic.InternalTree.Loom
