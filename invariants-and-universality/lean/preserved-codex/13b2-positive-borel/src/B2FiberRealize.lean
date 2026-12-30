import B2FiberElementary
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

def elementaryReturn (V : ZFCModel.{0}) (Q A X Y k ℓ : V.obj) :=
  ∃ T i I K Z P E F W q B f L g,
    subtreeCarrier V Q T i k ℓ I K Z P E F W q ∧
    returnCut V A k ℓ i I K E F W q B f L g ∧
    subtreeOwner V X k ℓ I K Z P E F ∧ seedBridge V A B f I K Z P E F ∧
    ∃ D R α r U p j, rankedRoster V X I K E F D R α r U p ∧
    V.sub L D ∧ V.mem D Y ∧ V.mem R Y ∧ V.mem α Y ∧ V.mem r Y ∧
    V.mem U Y ∧ V.mem p Y ∧ V.mem j Y ∧ fiberConstants V X U K p j ∧
    Elementary V X U j ∧ subtreeQuotient V X U j I K E F D p

theorem anchoredReturn.realize (r : anchoredReturn V Q A X Y k ℓ)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (y : Inaccessible V σ) (w : levels V σ H') (x : X = V.app H' σ)
    (b : Inaccessible V δ) (s' : levels V δ W') (e : Y = V.app W' δ)
    (z : V.mem X Y) : elementaryReturn V Q A X Y k ℓ := by
  subst Y
  obtain ⟨T,i,I,K,Z,P,E,F,W,q,B,f,L,g,c,d,o,br,D,R,α,r,U,p,l,t,inc,m,n,b₀,o₀,r₀,p₀⟩ := r
  have model : fiberModel V η H σ H' A B X U f I K Z P E F D p ℓ :=
    ⟨h,v,a,y,w,x,o.labels,fun x t => by
      obtain ⟨d,u,e⟩ := (o.tuples _).mp t
      exact ⟨_,_,u,e⟩,o.unary.input,br,l.reps,l.trans,l.collapse.2.1.map,l.onto,l.membership t⟩
  obtain ⟨j,q'⟩ := model.constants
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,d,o,br,_,_,_,_,_,_,_,l,inc,m,n,b₀,o₀,r₀,p₀,
    rank_map_mem b s' z r₀ q'.1,q',model.elementary q',model.quotient q'⟩


end IU13B2.Dyadic.InternalTree.Loom
