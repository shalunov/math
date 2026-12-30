import B2SectionGraphRecover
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


theorem sectionRows.install (r : sectionRows V D P Q U H t₀)
    (u : sectionSingle V U) (h : sectionSingle V H)
    (v : V.Map t₀ D Z) (a₁ : sectionBuild V X)
    (w : rowLimit V κ W) (sub : V.sub (V.app W κ) X)
    (d₀ : V.mem D (V.app W κ)) (p₀ : V.mem P (V.app W κ)) (q₀ : V.mem Q (V.app W κ))
    (z₀ : V.mem Z X) (u₀ : V.mem U X) (h₀ : V.mem H X) : V.mem t₀ X := by
  obtain ⟨N,n⟩ := V.cartesian P Q
  obtain ⟨A,a⟩ := V.relate D P (push t₀ (V.env U))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) (s 1) y) (by sets16410)
  obtain ⟨B,b⟩ := V.relate D N (push t₀ (push U (V.env H)))
    (fun s => ∃ a b, s 1 = V.ordered a b ∧
      ∃ y, V.atPair (s 2) (s 0) y ∧ branchValue V (s 3) (s 4) a b y)
    (by unfold branchValue; sets16410)
  obtain ⟨R,m,c⟩ := a₁ _ (sub _ d₀) _ z₀ _ u₀ _ h₀ _ (sub _ (w.rel d₀ p₀ a))
    _ (sub _ (w.rel d₀ (w.product p₀ q₀ n) b))
  have l : ∀ x y, V.mem x D → V.mem y Z → (V.atPair t₀ x y ↔ V.atPair R x y) :=
    fun _ _ dx zy => (r.recover u h n a b dx).trans (c.2 _ _ dx zy).symm
  suffices t₀ = R by rwa [this]
  apply V.laws.ext
  intro z
  constructor
  · intro f
    obtain ⟨_,dx,rfl⟩ := v.1 _ f
    exact (l _ _ dx (v.2 _ dx).1).mp f
  intro g
  obtain ⟨_,_,dx,zy,rfl⟩ := c.1 _ g
  exact (l _ _ dx zy).mpr g

end IU13B2.Dyadic.InternalTree.Loom
