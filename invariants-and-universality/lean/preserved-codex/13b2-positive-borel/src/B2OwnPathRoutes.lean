import B2OwnPathRounds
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

include h₅ c₅ l₅ e₅ l₀ l₁ e₀ e₁ room₀ in
theorem turnLine.routes :
    ∃ R₀ R₁, paddedMaps V Δ H L₀ L₁ D₀ E₀ E₁ R₀ R₁ ∧
      (∀ n, V.mem n V.omega → V.app R₀ n = (a₄ n).j) ∧
      (∀ n, V.mem n V.omega → V.app R₁ n = (b₅ n).k) := by
  obtain ⟨R₀,R₁,U,m₀,m₁,h,j⟩ := c₅.leftMap.paired c₅.rightMap
  have root : V.app L₀ V.empty = D := by rw [l₀ _ V.laws.infinity.1.1,h₅.origin];rfl
  refine ⟨R₀,R₁,⟨⟨_,m₀,m₁⟩,?_,?_,?_,?_,?_,?_⟩,h,j⟩
  · intro n w
    rw [h _ w,root,l₀ _ w]
    exact (pathNow.cut (h₅.live _ w)).path.arrow.1
  · intro n w
    rw [j _ w,root,l₁ _ w]
    exact (h₅.action _ w).side.path.arrow.1
  · rw [h _ V.laws.infinity.1.1,root,h₅.origin]
    exact room₀.start
  · intro n w z
    rw [h _ w,j _ w]
    exact ((h₅.action _ w).skip (Classical.byContradiction
      (fun p => z ((l₅ _ w).mpr p)))).2.1.symm
  · intro n k x w g y
    have a := V.omega_ord.1 _ w _ y.1
    rw [root,j _ w,e₀ _ w,j _ a,(e₅.2.2 _ w g _).mp y]
    exact (h₅.outward w ((l₅ _ w).mp g)).2.2.2.2.1 x
  intro n x w
  rw [root,h _ (V.laws.infinity.1.2 _ w),e₁ _ w,h _ w]
  exact (h₅.action _ w).route x

end IU13B2.Dyadic.InternalTree.Loom
