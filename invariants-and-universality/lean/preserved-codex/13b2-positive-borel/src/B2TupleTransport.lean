import B2SeedImages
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

theorem seed_transport (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem f X) (wx : V.mem V.omega X) (nw : V.mem n V.omega) (p : V.Map f n ℓ) :
    V.Map (V.app j f) n Y ∧ ∀ i, V.mem i n →
      V.app (V.app j f) i = V.app j (V.app f i) := by
  have eq := seed_images e tx ty a wx nw p
  have u (i) (v : V.mem i n) : V.app (V.app j f) i = V.app j (V.app f i) := by
    have hit : V.atPair (V.app j f) i (V.app j (V.app f i)) := (eq _).mpr ⟨_,v,rfl⟩
    apply V.laws.application _ _ _ hit
    intro b h
    obtain ⟨k,_,z⟩ := (eq _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj z
    rfl
  refine ⟨⟨?_,?_⟩,u⟩
  · intro z h
    obtain ⟨i,v,rfl⟩ := (eq _).mp h
    exact ⟨i,v,by rw [u _ v]⟩
  intro i v
  rw [u _ v]
  exact ⟨(e.1.2 _ (Emb.edge_mem tx a (p.2 _ v).2)).1,(eq _).mpr ⟨_,v,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
