import B2PolicyMovesRigid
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


theorem rowQuotient.diagonalGraph {i' : V.obj}
    (u : rowQuotient V η H A B X T f I K Z P E F W q ℓ)
    (m : V.Map i' X T) (a : subtreeDiagonal V X K I q i') :
    diagonalGraph V X T I K q i' := by
  obtain ⟨j,d⟩ := u.constants
  have e x y (s : V.mem x X) (t : V.atPair i' x y) : V.app j x = y := by
    obtain ⟨_,i,g,_,v,w,_,r,rfl⟩ := a _ _ t
    exact (u.constantCompare d (u.allRows i) v s (fun _ h => map_at v (w _ h))).symm.trans
      (map_at u.map r)
  refine ⟨?_,?_⟩
  · intro z t
    obtain ⟨x,n,rfl⟩ := m.1 _ t
    exact ⟨_,_,rfl,n,(m.2 _ n).1⟩
  intro x n y _
  refine ⟨a x y,?_⟩
  rintro ⟨s,i,g,_,v,w,_,r,rfl⟩
  have z := u.constantCompare d (u.allRows i) v n (fun _ h => map_at v (w _ h))
  have h := (z.trans (e _ _ n (m.2 _ n).2)).symm.trans (map_at u.map r)
  rw [← h]
  exact (m.2 _ n).2

theorem rowQuotient.unique {i' p' L' U' Z' P' : V.obj}
    (u : rowQuotient V η H A B X T f I K Z P E F W q ℓ)
    (c : subtreeCarrier V X T i κ ℓ I K Z P E F W q)
    (a : subtreeCarrier V X U' i' κ ℓ I K Z' P' E F L' p') :
    T = U' ∧ i = i' ∧ W = L' ∧ q = p' := by
  obtain ⟨rfl,rfl,rfl⟩ := c.classes.sameCollapse c.target a.classes a.target
  exact ⟨rfl,(u.diagonalGraph c.arrow.1 c.classes.diagonal).unique
    (u.diagonalGraph a.arrow.1 a.classes.diagonal),rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
