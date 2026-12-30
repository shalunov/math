import B2LowerRangeInputs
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

include r' d₁ in
theorem supportBase.after (l : clipLaw V X V.omega) (m : V.mem x A)
    (y : V.mem x (V.app e s₁.B)) : ∃ z, V.mem z s₁.B ∧ V.app e z = x := by
  have u := r'.selected
  have b := r'.lower.bridge
  have t := u.issuer.trans
  have q := innerEmbedding.ofFull u.image t u.target
  obtain ⟨_,f,p₀,D,w,h,a,c,v⟩ := (d₁.space _).mp m
  obtain ⟨g,n,k⟩ := l η r'.bounded r'.ordinal r'.guard _ r'.cut r'.level _ b.small _ p₀ _ w h
  have gx := u.source.trans _ r'.cut _ n
  have e₀ := innerEmbedding.ofFull u.arrow u.source.trans u.high.trans
  have jg : clipGraph V (V.app j s₁.K) (V.app j C) (V.app j f) (V.app j g) :=
    (e₀.read (clipGraph.ticket V 0 1 2 3) (push s₁.K (push C (push f (V.env g))))
      (by rintro (_|_|_|z); exact u.domain; exact r'.cut; exact p₀; exact gx)).mp k
  rw [← r'.image] at y
  have b₁ := jg.2 _ (u.cover _ c) _ y v
  have j₁ := jg.1
  rw [r'.agrees _ n] at b₁ j₁
  obtain ⟨z,m₀,_,z₀⟩ := q.graphRead (t _ r'.target _ (b.arrow.1.2 _ n).1)
    (t _ u.names _ c) b₁ (fun _ t' => (map_at j₁ t').symm.trans (map_at j₁ b₁))
  rw [r'.image,← z₀] at y
  exact ⟨z,(q.member m₀ r'.target).mp y,z₀⟩

end IU13B2.Dyadic.InternalTree.Loom
