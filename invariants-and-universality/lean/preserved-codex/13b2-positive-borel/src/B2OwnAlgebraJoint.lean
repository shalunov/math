import B2OwnAlgebraAfter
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


def pairGraph (V : ZFCModel.{0}) (X f g r : V.obj) :=
  ∀ p q, V.mem p X → V.mem q X → ∀ z, V.atPair r (V.ordered p q) z ↔
    ∃ x y, V.atPair f p x ∧ V.atPair g q y ∧ z = V.ordered x y

theorem pairGraph.make (V : ZFCModel.{0}) (X f g : V.obj) :
    ∃ r, pairGraph V X f g r := by
  obtain ⟨P,p⟩ := V.cartesian X X
  obtain ⟨Q,q⟩ := V.cartesian (V.sUnion (V.sUnion f)) (V.sUnion (V.sUnion g))
  obtain ⟨r,m⟩ := V.relate P Q (push f (V.env g))
    (fun s => ∃ a b x y, s 0 = V.ordered a b ∧ V.atPair (s 2) a x ∧ V.atPair (s 3) b y ∧
      s 1 = V.ordered x y) (by sets16410)
  change V.Rel P Q r (fun i j => ∃ a b x y, i = V.ordered a b ∧ V.atPair f a x ∧
    V.atPair g b y ∧ j = V.ordered x y) at m
  refine ⟨r,?_⟩
  intro a b u v z
  constructor
  · intro e
    obtain ⟨a',b',x,y,d,l,t,h⟩ := (relationAt m e).2.2
    obtain ⟨rfl,rfl⟩ := ordered_inj d
    exact ⟨_,_,l,t,h⟩
  rintro ⟨x,y,d,e,rfl⟩
  exact (m.2 _ _ ((product_entry p _ _).mpr ⟨u,v⟩)
    ((product_entry q _ _).mpr ⟨upperOfGraph d,upperOfGraph e⟩)).mpr ⟨a,b,x,y,rfl,d,e,rfl⟩

theorem pairGraph.sole (l : pairGraph V X f F R) (u : V.mem p X) (v : V.mem q X)
    (a : soleValue V f p x) (b : soleValue V F q y) :
    soleValue V R (V.ordered p q) (V.ordered x y) := by
  refine ⟨(l _ _ u v _).mpr ⟨_,_,a.1,b.1,rfl⟩,?_⟩
  intro w d
  obtain ⟨k,j,i,t,rfl⟩ := (l _ _ u v _).mp d
  rw [a.2 _ i,b.2 _ t]

end IU13B2.Dyadic.InternalTree.Loom
