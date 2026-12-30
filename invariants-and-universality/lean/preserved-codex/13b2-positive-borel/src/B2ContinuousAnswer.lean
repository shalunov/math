import B2ContinuousNoRanks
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


theorem frameRequest.alwaysAnswered
    (p₀ : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (y : V.mem η κ)
    (r₀ : risingStock V W) (cg : Count V G₁)
    (edges : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K ξ E,
      internalIssuer V L W G₁ k m j C B N μ ℓ J' K ξ E)
    {params : List V.obj} {req : copyRequest V}
    (u : frameRequest V L I J U F (V.app H η) params req W') :
    req.target = V.app H η ∧ (∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
      OriginalGoodAttemptLimit V req.stages req.order req.root req.target := by
  obtain ⟨L',J',P,A,T,f,π,R,E,e,_,o,_,q,t,w,i⟩ := u.source
  obtain ⟨H',l⟩ := v.restrict h.1.1 y
  have base : chartBase V (V.app L' V.empty) :=
    (e.trans (v.agree l h.1.1 (below_top y) (at_top _ _))).symm ▸ chartBase.rank a l
  refine ⟨i.2.2.2.2.2.1.trans e,?_⟩
  rcases o.frameGame w q t base h v x i with win|⟨_,_,_,α,_,d,_⟩
  · exact win
  exact (p₀.noContinuous h v x a y r₀ cg edges α d).elim

end IU13B2.Dyadic.InternalTree.Loom
