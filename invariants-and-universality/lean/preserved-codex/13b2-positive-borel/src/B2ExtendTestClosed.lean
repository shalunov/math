import B2ExtendTestAlgebra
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


theorem frontAlgebra.closed (u : frontAlgebra V U W P Q H R)
    (o : V.sub n m) (a : codes V n X U) (b : codes V n Y W)
    (c : codes V m X P) (d : codes V m Y Q) (h : IU13B1.Large.Closed V m X Y P Q H) :
    IU13B1.Large.Closed V n X Y U W R := by
  constructor
  · intro i j x y D E w
    apply (u _ _).mpr
    rcases w with ⟨l,r⟩|⟨l,r⟩
    · obtain ⟨F,f⟩ := Emb.atom_set c (o _ x) (o _ y) True
      obtain ⟨G,g⟩ := Emb.atom_set d (o _ x) (o _ y) True
      exact ⟨_,_,h.atoms _ _ (o _ x) (o _ y) _ _ (.inl ⟨f,g⟩),
        frontBlock.atom a c x y l f,frontBlock.atom b d x y r g⟩
    obtain ⟨F,f⟩ := Emb.atom_set c (o _ x) (o _ y) False
    obtain ⟨G,g⟩ := Emb.atom_set d (o _ x) (o _ y) False
    exact ⟨_,_,h.atoms _ _ (o _ x) (o _ y) _ _ (.inr ⟨f,g⟩),
      frontBlock.atom a c x y l f,frontBlock.atom b d x y r g⟩
  · intro D E v B C s t
    obtain ⟨F,G,r,f,g⟩ := (u _ _).mp v
    obtain ⟨A₁,x⟩ := Emb.difference V P F
    obtain ⟨A₂,y⟩ := Emb.difference V Q G
    exact (u _ _).mpr ⟨_,_,h.neg _ _ r _ _ x y,f.minus s x,g.minus t y⟩
  · intro D E A B v w C L s t
    obtain ⟨F,G,r,f,g⟩ := (u _ _).mp v
    obtain ⟨J,K,z,j,k⟩ := (u _ _).mp w
    obtain ⟨A₁,x⟩ := Emb.intersection V F J
    obtain ⟨A₂,y⟩ := Emb.intersection V G K
    exact (u _ _).mpr ⟨_,_,h.conj _ _ _ _ r z _ _ x y,f.meet j s x,g.meet k t y⟩
  intro i e D E v B C s t
  obtain ⟨F,G,r,f,g⟩ := (u _ _).mp v
  obtain ⟨A₁,x⟩ := IU13B1.Large.Lift.project_set c f.2.1 i
  obtain ⟨A₂,y⟩ := IU13B1.Large.Lift.project_set d g.2.1 i
  exact (u _ _).mpr ⟨_,_,h.some _ (o _ e) _ _ r _ _ x y,
    f.project o a c e s x,g.project o b d e t y⟩

end IU13B2.Dyadic.InternalTree.Loom
