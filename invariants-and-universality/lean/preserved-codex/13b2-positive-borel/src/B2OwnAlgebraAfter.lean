import B2OwnAlgebraSize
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


theorem relationAt {d : V.obj → V.obj → Prop} (l : V.Rel X Y R d)
    (e : V.atPair R x y) : V.mem x X ∧ V.mem y Y ∧ d x y := by
  obtain ⟨a,b,u,v,g⟩ := l.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj g
  exact ⟨u,v,(l.2 _ _ u v).mp e⟩

def afterGraph (V : ZFCModel.{0}) (X f g r : V.obj) :=
  ∀ x, V.mem x X → ∀ z, V.atPair r x z ↔ ∃ y, V.atPair f x y ∧ V.atPair g y z

theorem afterGraph.make (V : ZFCModel.{0}) (X f g : V.obj) :
    ∃ r, afterGraph V X f g r := by
  obtain ⟨r,m⟩ := V.relate X (V.sUnion (V.sUnion g)) (push f (V.env g))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) y (s 1)) (by sets16410)
  refine ⟨r,?_⟩
  intro x a z
  refine ⟨fun e => (relationAt m e).2.2,?_⟩
  rintro ⟨y,d,e⟩
  exact (m.2 _ _ a (upperOfGraph e)).mpr ⟨y,d,e⟩

theorem afterGraph.sole (l : afterGraph V X f F R) (u : V.mem x X)
    (a : soleValue V f x y) (b : soleValue V F y z) : soleValue V R x z := by
  refine ⟨(l _ u _).mpr ⟨_,a.1,b.1⟩,?_⟩
  intro w d
  obtain ⟨k,p,q⟩ := (l _ u _).mp d
  exact b.2 _ ((a.2 _ p) ▸ q)

end IU13B2.Dyadic.InternalTree.Loom
