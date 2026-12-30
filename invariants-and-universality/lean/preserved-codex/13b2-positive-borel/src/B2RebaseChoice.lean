import B2RebasePivot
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



structure returnData (V : ZFCModel.{0}) where
  B : V.obj
  f : V.obj
  I : V.obj
  K : V.obj
  Z : V.obj
  P : V.obj
  E : V.obj
  F : V.obj
  L : V.obj
  q : V.obj

def returnData.values (d : returnData V) (w : V.obj) : List V.obj :=
  lowData (V := V) d.B d.f w d.I d.P d.E d.F d.L d.q

def returnData.base (d : returnData V) (A k w : V.obj) :=
  lowCopy V A d.B d.f k w d.I d.K d.Z d.P d.E d.F d.L d.q

def returnData.newArrow (d : returnData V) (π u X D Y A k w : V.obj) :=
  secondMount V π u X D Y A d.B d.f k w d.I d.K d.Z d.P d.E d.F d.L d.q

def returnData.original (d : returnData V) (Q A X Y k w : V.obj) :=
  ∃ T i W q, subtreeCarrier V Q T i k w d.I d.K d.Z d.P d.E d.F W q ∧
    returnCut V A k w i d.I d.K d.E d.F W q d.B d.f d.L d.q ∧
    d.base A k w ∧
    ∃ D R α r U p j, rankedRoster V X d.I d.K d.E d.F D R α r U p ∧
    V.mem D Y ∧ V.mem R Y ∧ V.mem α Y ∧ V.mem r Y ∧
    V.mem U Y ∧ V.mem p Y ∧ V.mem j Y ∧ fiberConstants V X U d.K p j ∧
    subtreeCarrier V X U j k w d.I d.K d.Z d.P d.E d.F D p ∧
    returnCut V A k w j d.I d.K d.E d.F D p d.B d.f d.L d.q ∧
    commonCode V X Q T U w d.B d.L d.q

theorem codedReturn.data (r : codedReturn V Q A X Y k w)
    (o : V.Ordinal w) (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (t : scaleCodes V Q) (l : hasDiagonal V Q) (m : V.mem A Q) :
    ∃ d : returnData V, d.original Q A X Y k w ∧ d.base A k w ∧
      ∀ z ∈ d.values w, V.mem z Q := by
  obtain ⟨T,i,I,K,Z,P,E,F,W,q,B,f,L,g,c,b,e,s⟩ := r
  have u : lowCopy V A B f k w I K Z P E F L g :=
    ⟨c.owns.less,o,c.owns.labels,c.owns.tuples,e,b.classes,b.fixes,b.jump,b.span⟩
  exact ⟨⟨B,f,I,K,Z,P,E,F,L,g⟩,⟨T,i,W,q,c,b,u,s⟩,u,u.mounted h v a c.owns t l m⟩

end IU13B2.Dyadic.InternalTree.Loom
