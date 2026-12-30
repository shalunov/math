import B2StrictCopyRange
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


variable (u₁ : selectedSupport V X B j K Y N e I ℓ)
variable (d₁ : seedImage V X B j K I e A)

include u₁ d₁ in
theorem selectedSupport.hull (q : ∀ φ, shortChoice V X φ) : innerHull V B A := by
  have tx := u₁.source.trans
  have ty := u₁.high.trans
  have k := u₁.domain
  have a := u₁.arrow
  refine ⟨d₁.sub,ty,?_,u₁.hit d₁ q⟩
  intro x y h v
  obtain ⟨xb,f,m,D,d,l,b,s,w⟩ := (d₁ _).mp h
  obtain ⟨yb,g₀,m₀,D₀,d₀,l₀,b₀,s₀,w₀⟩ := (d₁ _).mp v
  obtain ⟨t,r₁,r₂,tm,r',s',p₁,p₂⟩ := u₁.merge s s₀
  obtain ⟨U,c,p,i,n,z⟩ := (q .bot _ k u₁.small).2 _ m _ m₀ _ r' _ s'
  have jf := fixedMapUp (ty _ (a.1.2 _ d).1) (elementary_literal_map_image a tx ty k d m l)
  have jg := fixedMapUp (ty _ (a.1.2 _ d₀).1) (elementary_literal_map_image a tx ty k d₀ m₀ l₀)
  have jp := elementary_literal_map_image a tx ty k c i n
  have p₃ := z.move a tx ty k m m₀ r' s' i
  have z₁ := jp.2 _ (u₁.cover _ tm)
  have cp := u₁.high.close.lists ty
  have ab := ty _ (cp.insert.pairs ty cp.omega _ _ xb yb) _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have m₁ := u₁.cover _ s
  have m₂ := u₁.cover _ s₀
  have z₂ := p₃ _ _ z₁.2 _ ab ⟨_,m₁,p₁,_,w,_,m₂,p₂,_,w₀,rfl⟩
  have y₁ := z₂.read (u₁.pure.move a tx ty k) m₁ m₂ p₁ p₂ jf jg
  rw [map_at jf w,map_at jg w₀] at y₁
  exact (d₁ _).mpr ⟨ab,p,i,U,c,n,t,tm,by rw [← y₁]; exact z₁.2⟩

end IU13B2.Dyadic.InternalTree.Loom
