import B2RegularFoldRun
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


def nestedPair (V : ZFCModel.{0}) (X Q W₀ ℓ β η μ w δ : V.obj) :=
  ∃ d : returnData V, 
  let A := V.app W₀ η
  let Y := V.app W₀ δ
  let k := μ
  ∃ T i W q, d.formed Q A X k w T i W q ∧
    ∃ D R α r U p j, rankedRoster V X d.I d.K d.E d.F D R α r U p ∧
    V.mem D Y ∧ V.mem R Y ∧ V.mem α Y ∧ V.mem r Y ∧
    V.mem U Y ∧ V.mem p Y ∧ V.mem j Y ∧ fiberConstants V X U d.K p j ∧
    subtreeCarrier V X U j k w d.I d.K d.Z d.P d.E d.F D p ∧
    returnCut V A k w j d.I d.K d.E d.F D p d.B d.f d.L d.q ∧
    commonCode V X Q T U w d.B d.L d.q ∧
    ∃ R₀, entryPick V U d.I D p R₀ ∧ ∃ C, V.mem C Q ∧ V.mem C U ∧
      stageLevel V Q w C ∧ stageLevel V U w C ∧ nestedDescent V X Q W₀ ℓ β η μ w U j R₀ C d

theorem localMove.nestedAt (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (a : Inaccessible V η) (t : V.mem η ℓ) (b : Inaccessible V β)
    (m : V.mem ℓ β) (u : Inaccessible V σ) (l : V.mem β σ) (z : V.mem σ δ)
    (k₁ : V.mem μ η) (n₀ : V.mem w β)
    (hw : Inaccessible V w) (j₁ : matchedPair V (V.app W σ) r.T W ℓ β η μ w δ) :
    nestedPair V (V.app W σ) r.T W ℓ β η μ w δ := by
  obtain ⟨s,T,i,W',q,form,D,R',α,r₀,U,p,i',c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,
    e₁,e₂,com,R₀,pick,C,cy,cu,cr,cs,run⟩ := j₁
  exact ⟨s,T,i,W',q,form,D,R',α,r₀,U,p,i',c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,
    e₁,e₂,com,R₀,pick,C,cy,cu,cr,cs,
    r.nestedDescent a t b m u l z s form.2.2.2.1 n₀ k₁ hw ⟨e₁,e₂⟩ cu cs run⟩

end IU13B2.Dyadic.InternalTree.Loom
