import B2OwnStepCommon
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


theorem upperPath.widerIssuer
    (p : upperPath V D T i δ a₀.H) (p' : upperPath V D X j δ a₀.H)
    (c : chartLists V D) (l : Woodin V δ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (m : V.mem A X) (u : stageLevel V X η A)
    (req : stretches V T δ V.omega μ Y Z₂ χ z)
    (me : V.mem μ η) (iy : V.mem Y A)
    (lw : V.mem ℓ w) (wd : V.mem w δ) (cw : V.mem χ w) (hw : Inaccessible V w) :
    ∃ σ, Inaccessible V σ ∧ V.mem σ δ ∧ V.mem w σ ∧
      ∃ S : returnData V, ownedIssuer V T (V.app i (V.app a₀.H σ)) A μ w S ∧
        V.atPair (V.app S.f Y) Z₂ z ∧
        ∃ B L q f, ownedQuotient V D X j δ a₀.H A η μ w B L q S ∧
          fiberConstants V X B S.K q f ∧ Elementary V X B f ∧
          subtreeQuotient V X B f S.I S.K S.E S.F L q ∧
          issuedRestriction V X B f μ w S.I S.K ∧
          (∀ x, V.mem x μ → V.app f x = x) ∧
          returnCut V A μ w f S.I S.K S.E S.F L q S.B S.f S.L S.q ∧
          sharedRank V T B w := by
  obtain ⟨σ,h,s,h',S,r,e,B,L,q,f,y,t,a,z',b₁,b₂,b₃⟩ :=
    p.agreeingIssuer p' c l same b ld el x m u req me iy lw wd cw hw
  refine ⟨σ,h,s,h',S,r,e,B,L,q,f,y,t,a,z',b₁,b₂,b₃,p.raiseLevel h s h' hw.1.1 ?_⟩
  obtain ⟨v,r',g⟩ := p.commonLevel p' same b ld el x m u
  obtain ⟨_,lev,em⟩ := p.lower h s (h.1.1.1 _ h' _ (hw.1.1.1 _ lw _ el)) v r'
  have sub := p.target _ (p.level h s).2.2.2.1
  exact y.common t hw.1.1 r em lev (fun _ a _ d => g.regular _ a _ (sub _ d))
    (p.window h s).2.2.2.2


end IU13B2.Dyadic.InternalTree.Loom
