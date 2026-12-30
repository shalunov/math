import B2LowerRangeCutback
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (r' : supportBase s₁ X B j Y N e C μ ℓ η)
variable (d₁ : comparedSpan V X B j s₁.K s₁.I e A T p i g₁)

structure sameLower (s : returnData V) (X B j Y N e C μ ℓ η A T p i g : V.obj) : Prop where
  data : supportBase s X B j Y N e C μ ℓ η
  span : comparedSpan V X B j s.K s.I e A T p i g
  image : V.app i C = s.B
  before : ∀ x, V.mem x C → V.app i x = V.app s.f x
  after : ∀ x, V.mem x s.B → V.mem x T ∧ V.app g x = V.app e x
  labels : ∀ a, V.mem a s.I → V.app p (V.app e a) = a
  full : NominalSpan V X T i s.I

include r' d₁ in
theorem supportBase.original (l : clipLaw V X V.omega) :
    sameLower s₁ X B j Y N e C μ ℓ η A T p i g₁ := by
  have u := r'.lower.bridge
  have k := u.target _ (u.arrow.1.2 _ u.small).1
  have fixed (a) (m : V.mem a s₁.I) := r'.fixed d₁ l (k _ (u.cover _ m))
  obtain ⟨g,s,t⟩ := r'.cutback d₁ l
  obtain ⟨J,c,_,n⟩ := d₁.footprint r'.selected
  have y : J = s₁.I := by
    apply V.laws.ext
    intro z
    rw [c]
    constructor
    · rintro ⟨a,m,rfl⟩
      rwa [fixed _ m]
    exact fun m => ⟨_,m,(fixed _ m).symm⟩
  exact ⟨r',d₁,g,s,t,fixed,by rwa [← y]⟩

end IU13B2.Dyadic.InternalTree.Loom
