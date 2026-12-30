import B2OwnBoundStore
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

theorem arenaSetup.smallNext {P₁ : V.obj → Prop}
    (r : arenaSetup a₂ D i J K F A f)
    (g : widthStep V X B Y j ℓ P₁) (l : V.mem ℓ δ) (z : V.AtMost X D) :
    V.AtMost Y D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_⟩ := g
  have h := r.pin.path.root
  have lb := tuplesLow h.base h.large l (K:=_) (by
    intro x w
    obtain ⟨n,e,m⟩ := ((a.labels _).mp w).1
    exact ⟨_,e,m.map⟩)
  have u := r.data.charts
  obtain ⟨P,b⟩ := V.cartesian X D
  obtain ⟨Q,c⟩ := V.cartesian D D
  refine V.trans (fixedBoundOnto a.classes.map a.classes.onto)
    (V.trans (sub_bound (b:=P) ?_) (V.trans (product_bound b c z (V.refl_bound _)) (sub_bound ?_)))
  · intro t v
    obtain ⟨p,s,rfl,w,w'⟩ := a.classes.classes.1 _ v
    exact (product_entry b _ _).mpr ⟨w,u.trans _ (h.contains _ lb) _ w'⟩
  intro t v
  obtain ⟨p,s,w,w',rfl⟩ := (c t).mp v
  exact u.insert.pairs u.trans u.omega _ _ w w'

def turnState.small (D : V.obj) (s : turnState V) :=
  V.AtMost s.X D ∧ ∀ p, V.mem p s.n → ∀ B k g t l,
    V.app s.R p = historyRow V B k g t l → V.AtMost B D

theorem turnLink.bound (h : turnLink a₂ D f s₂ s₃ b₂)
    (r : arenaSetup a₂ D i J K F A f) (z : s₂.small D) : V.AtMost b₂.B D := by
  obtain ⟨_,u⟩ := h.mark
  rcases u with g|⟨_,_,_,_,_,_,_,_,v,e,_,q,_⟩
  · rw [g.2.1]
    exact z.1
  exact r.smallNext q h.low (z.2 _ v _ _ _ _ _ e)

end IU13B2.Dyadic.InternalTree.Loom
