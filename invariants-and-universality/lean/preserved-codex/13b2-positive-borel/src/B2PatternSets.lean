import B2PatternFront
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


theorem levelTree.smallNodes (h : Inaccessible V κ)
    (v : levels V κ H) (m : V.mem γ κ) (t : levelTree V γ T) :
    ∃ Z R, nodeEdges V Z R ∧ V.mem Z (V.app H κ) ∧ V.mem R (V.app H κ) ∧
      ∀ i, V.mem i V.omega → V.sub (V.app T i) Z ∧ V.mem (V.app T i) (V.app H κ) := by
  obtain ⟨D,p⟩ := V.cartesian V.omega γ
  have y := column_product h v (rank_omega_mem h v) (v.ordinals h.1.1 (at_top _ _) _ m) p
  have z := rank_power_mem h v y
  obtain ⟨R,r⟩ := nodeEdges.exists_edges V (V.power D)
  refine ⟨_,_,r,z,rank_subset_mem v (rank_power_mem h v z) ?_,?_⟩
  · intro q a
    obtain ⟨i,j,u,w,rfl,_⟩ := (r _).mp a
    apply (V.laws.power_spec _ _).mpr
    intro x t
    rcases (V.laws.pair_spec _ _ _).mp t with rfl|rfl
    · exact u
    exact w
  intro i iw
  have b : V.sub (V.app T i) (V.power D) := fun _ c => finiteWord.bound p iw (t.1 _ iw _ c)
  exact ⟨b,rank_subset_mem v z b⟩

end IU13B2.Dyadic.InternalTree.Loom
