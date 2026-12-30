import B2PatternRestrict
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


theorem frameRequest.labels {params : List V.obj} {req : copyRequest V}
    (u : frameRequest V L I J U F Q params req W')
    (p₀ : fixedFrame V L I J U F) (t : V.isTrans Q)
    (v : oldPlayLabels V L I J T R X W d) (b : labelBound V Q T R X W d)
    (w : V.Map W V.omega B) (m : V.Map T V.omega D)
    (nw : W ∈ params) (nb : B ∈ params) (nr : R ∈ params) (nt : T ∈ params) :
    ∃ W₁, stagePattern V req.order req.arrows req.stages req.root T R X W₁ d := by
  obtain ⟨L',J',P,A,Z,f,π,Y,E,e,r,o,a,q,_,_,i⟩ := u.source
  obtain ⟨h,_,j,l,p,_⟩ := i
  rw [h,j,l,p]
  exact ⟨_,q.readLabels (v.restrictTo p₀ t b r o e) (a _ nw) (a _ nb) w (a _ nr) (a _ nt) m⟩

def internalRequests (V : ZFCModel.{0}) : Set (copyRequest V) :=
  {q | ∃ L I J U F W G₁ H κ η W' params,
    fixedFrame V L I J U F ∧ Inaccessible V κ ∧ levels V κ H ∧ V.app L V.empty = V.app H κ ∧
    Inaccessible V η ∧ V.mem η κ ∧ risingStock V W ∧ Count V G₁ ∧
    (∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K ξ E,
      internalIssuer V L W G₁ k m j C B N μ ℓ J' K ξ E) ∧
    frameRequest V L I J U F (V.app H η) params q W'}

theorem internalRequests.answer (V : ZFCModel.{0}) : branchAnswers V (internalRequests V) := by
  rintro q ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,h,v,x,a,y,r,c,edges,u⟩
  exact (frameRequest.alwaysAnswered d h v x a y r c edges u).2.1

end IU13B2.Dyadic.InternalTree.Loom
