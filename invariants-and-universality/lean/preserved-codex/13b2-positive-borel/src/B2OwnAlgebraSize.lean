import B2OwnAlgebraValues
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


def orderedClosed (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ x y, V.mem x X → V.mem y X → V.mem (V.ordered x y) X

theorem parameterHull.bound (r : parameterHull V K X A) (c : V.AtMost K V.omega)
    (s : V.sub V.omega X) (p : orderedClosed V X) :
    V.AtMost A X := by
  obtain ⟨e,m,i⟩ := c
  obtain ⟨_,q⟩ := V.relate A X (push K (push X (V.env e)))
    (fun s => ∃ f x k, V.mem f (s 2) ∧ V.mem x (s 3) ∧ V.atPair (s 4) f k ∧
      s 1 = V.ordered k x ∧ soleValue V f x (s 0)) (by unfold soleValue; sets16410)
  change V.Rel A X _ (fun a b => ∃ f x k, V.mem f K ∧ V.mem x X ∧ V.atPair e f k ∧
      b = V.ordered k x ∧ soleValue V f x a) at q
  refine disjoint_codes q ?_ ?_
  · intro a u
    obtain ⟨f,x,v,w,t⟩ := (r a).mp u
    exact ⟨_,p _ _ (s _ (m.2 _ v).1) w,f,x,_,v,w,(m.2 _ v).2,rfl,t⟩
  rintro a b y _ _ _ ⟨f,x,k,u,_,d,rfl,z⟩ ⟨g,x',k',v,_,l,eq,z'⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  have e := i _ _ u v ((map_at m d).trans (map_at m l).symm)
  subst g
  exact z.single z'

theorem chartHull.sourceCount (r : chartHull V P K T f) : V.AtMost K V.omega :=
  V.trans (show V.AtMost K T from ⟨_,r.c.maps.1,r.c.injective⟩) r.c.count

end IU13B2.Dyadic.InternalTree.Loom
