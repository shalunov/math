import B2SectionLocalPrepare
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


theorem frameRequest.removeFirst {params : List V.obj} {req : copyRequest V}
    (r : frameRequest V L I J U F Q (u :: params) req W) :
    frameRequest V L I J U F Q params req W := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,d,h⟩ := r.source
  exact ⟨_,_,_,_,_,_,_,_,_,a,b,c,fun x m => d x (List.mem_cons_of_mem _ m),h⟩

theorem fixedFrame.issuedBranch
    (p₀ : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (y : V.mem η κ) (b : Inaccessible V β)
    (bk : V.mem β κ) (bw : V.mem V.omega β)
    (r₀ : risingStock V W) (cg : Count V G₁)
    (edges : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K ξ E,
      rootBoundedIssuer V L J W β G₁ k m j C B N μ ℓ J' K ξ E)
    (params : List V.obj) :
    ∃ req W', frameRequest V L I J U F (V.app H η) params req W' ∧
      req.target = V.app H η ∧
      (∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
      OriginalGoodAttemptLimit V req.stages req.order req.root req.target := by
  obtain ⟨w,u⟩ := chartHull.putCount cg
  obtain ⟨req,W',p,q,t⟩ := p₀.preparedGame h v x a y bk bw (w :: params)
  refine ⟨_,_,p.removeFirst,q,?_⟩
  rcases t with r|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s₃,m⟩
  · exact r
  have aa := u _ _ _ _ s₃.collapsed.copy.placed.hull (m _ (by simp))
  exfalso
  apply s₃.noRank h v x b bw r₀
  intro k m j kw mw pred ar
  obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := edges k m j kw mw pred ar
  obtain ⟨l,r⟩ := s₃.restrictIssuer h v x b bw kw mw e aa
  exact ⟨_,_,_,_,_,_,_,_,_,l,e.high,r,e.oldLevel.1,e.oldLevel.2,e.newLevel.1,e.newLevel.2,e.support⟩

end IU13B2.Dyadic.InternalTree.Loom
