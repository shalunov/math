import B2FactorLiftRun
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


def factorPair (V : ZFCModel.{0}) (X Q W₀ ℓ β η μ w δ : V.obj) :=
  ∃ d : returnData V, 
  let A := V.app W₀ η
  let Y := V.app W₀ δ
  let k := μ
  ∃ T i W q, subtreeCarrier V Q T i k w d.I d.K d.Z d.P d.E d.F W q ∧
    returnCut V A k w i d.I d.K d.E d.F W q d.B d.f d.L d.q ∧
    d.base A k w ∧
    ∃ D R α r U p j, rankedRoster V X d.I d.K d.E d.F D R α r U p ∧
    V.mem D Y ∧ V.mem R Y ∧ V.mem α Y ∧ V.mem r Y ∧
    V.mem U Y ∧ V.mem p Y ∧ V.mem j Y ∧ fiberConstants V X U d.K p j ∧
    subtreeCarrier V X U j k w d.I d.K d.Z d.P d.E d.F D p ∧
    returnCut V A k w j d.I d.K d.E d.F D p d.B d.f d.L d.q ∧
    commonCode V X Q T U w d.B d.L d.q ∧
    ∃ R₀, entryPick V U d.I D p R₀ ∧ factoredDescent V X Q W₀ ℓ β η μ w U j R₀ d

theorem localMove.factorPairAt (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (a : Inaccessible V η) (t : V.mem η ℓ) (b : Inaccessible V β)
    (m : V.mem ℓ β) (u : Inaccessible V σ) (l : V.mem β σ) (z : V.mem σ δ)
    (s' : exactStrength V δ W ℓ r.T) (d : belowCriticalClosed V κ r.T)
    (k₁ : V.mem μ η) (n₀ : V.mem w β)
    (j₁ : codedReturn V r.T (V.app W η) (V.app W σ) (V.app W δ) μ w) :
    factorPair V (V.app W σ) r.T W ℓ β η μ w δ := by
  have o := r.issuer.h.1.1
  have v := r.issuer.v
  have g₀ := u.1.1.1 _ l _ (b.1.1.1 _ m _ t)
  have e := o.1 _ z _ g₀
  obtain ⟨H₁,v₁⟩ := v.restrict o e
  obtain ⟨H₂,v₂⟩ := v.restrict o z
  have h₁ := v.agree v₁ o (below_top e) (at_top _ _)
  have h₂ := v.agree v₂ o (below_top z) (at_top _ _)
  have x : V.mem (V.app W η) (V.app W σ) :=
    (v.2 _ (below_top z) _).mpr ⟨_,g₀,fun _ p => p⟩
  have y : V.mem (V.app W η) r.T := s'.2.2.1 _ ((v.2 _ (below_top s'.2.1) _).mpr
    ⟨_,t,fun _ p => p⟩)
  have c : scaleCodes V (V.app W σ) := by rw [h₂]; exact scaleCodes.rank u v₂
  have g : hasDiagonal V (V.app W σ) := by rw [h₂]; exact hasDiagonal.rank u v₂
  obtain ⟨s,v₃,x₁,u₁⟩ := j₁.data (ord_mem b.1.1 n₀) a v₁ h₁ (c.image r.after r.step x)
    (g.image r.step r.before r.after x) y

  have run := r.secondDescent a t b m u l z s' d s x₁ n₀ k₁ u₁
  obtain ⟨T,i,W',q,a₁,a₂,b₁,D,R',α,r₀,U,p,i',c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,c₁₀,c₁₁,c₁₂⟩ := v₃
  obtain ⟨R₀,pick⟩ := c₁₀.classes.pick
  exact ⟨s,_,_,_,_,a₁,a₂,b₁,_,_,_,_,_,_,_,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,c₁₀,c₁₁,c₁₂,_,pick,
    r.factoredDescent a t b m u l z s x₁ n₀ u₁ ⟨c₁₀,c₁₁⟩ pick run⟩

end IU13B2.Dyadic.InternalTree.Loom
