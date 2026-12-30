import B2OwnBoundSize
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

theorem turnState.startSmall (a : issuedArena G a₀ ξ) (D i : V.obj) :
    (turnState.start a D i).small D :=
  ⟨V.refl_bound _,fun _ w => (V.laws.empty_spec _ w).elim⟩

theorem turnLink.labelBound (h : turnLink a₂ D f s₂ s₃ b₂)
    (a : turnState.live a₂ D J s₂) (b : turnState.live a₂ D J s₃) : V.mem b₂.t δ := by
  have i : V.mem s₂.n s₃.n := h.time.symm ▸ at_top V s₂.n
  obtain ⟨_,_,_,_,_,_,_,e,_,_,_,v⟩ := pathNow.prior b _ i
  obtain ⟨_,_,_,z,_⟩ := historyRow.inj (((h.entries a).1).symm.trans e)
  exact z.symm ▸ v.below

theorem turnLink.nextSmall (h : turnLink a₂ D f s₂ s₃ b₂)
    (r : arenaSetup a₂ D i J K F A f) (z : s₂.small D)
    (a : turnState.live a₂ D J s₂) (b : turnState.live a₂ D J s₃) : s₃.small D := by
  refine ⟨r.smallNext h.back (h.labelBound a b) z.1,?_⟩
  intro p w B k g t l e
  rw [h.time,V.mem_succ] at w
  rcases w with w|rfl
  · rw [(h.entries a).2 _ w] at e
    exact z.2 _ w _ _ _ _ _ e
  rw [(h.entries a).1] at e
  rw [←(historyRow.inj e).1]
  exact h.bound r z

end IU13B2.Dyadic.InternalTree.Loom
