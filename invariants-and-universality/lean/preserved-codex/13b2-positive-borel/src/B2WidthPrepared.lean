import B2WidthCompare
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


def widthPair (V : ZFCModel.{0}) (X Q W₀ ℓ β η μ w δ : V.obj) :=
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
    ∃ R₀, entryPick V U d.I D p R₀ ∧ factoredDescent V X Q W₀ ℓ β η μ w U j R₀ d

theorem localMove.widthPairAt (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (a : Inaccessible V η) (t : V.mem η ℓ) (b : Inaccessible V β)
    (m : V.mem ℓ β) (u : Inaccessible V σ) (l : V.mem β σ) (z : V.mem σ δ)
    (s' : exactStrength V δ W ℓ r.T) (d : belowCriticalClosed V κ r.T)
    (k₁ : V.mem μ η) (n₀ : V.mem w β)
    (j₁ : widthSystem V r.T μ w) :
    widthPair V (V.app W σ) r.T W ℓ β η μ w δ := by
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
  obtain ⟨s,T,i,W',q,form⟩ := j₁.cut a v₁ h₁ u v₂ h₂ y x k₁ (u.1.1.1 _ l _ n₀)
    (c.image r.after r.step x) (g.image r.step r.before r.after x)
  obtain ⟨D,R',α,r₀,U,p,i',c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,ed⟩ :=
    form.second a v₁ h₁ u v₂ h₂ k₁ (u.1.1.1 _ l _ n₀) r.issuer.h v (column_level v z)
  have code := form.compare a v₁ h₁ k₁ y c r.step ed
  have base := form.2.2.2.1
  have pre := form.2.2.2.2.1
  have run := r.secondDescent a t b m u l z s' d s base n₀ k₁ pre
  obtain ⟨R₀,pick⟩ := ed.1.classes.pick
  exact ⟨s,_,_,_,_,form,_,_,_,_,_,_,_,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,ed.1,ed.2,code,_,pick,
    r.factoredDescent a t b m u l z s base n₀ pre ed pick run⟩

end IU13B2.Dyadic.InternalTree.Loom
