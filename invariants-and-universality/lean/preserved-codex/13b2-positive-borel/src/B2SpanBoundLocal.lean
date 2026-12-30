import B2SpanBoundNoGlobal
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}


/-- The two actual quotient tables are evaluated on source-owned
subsets. Only the common label domain and its image are used below. -/
def relativeStep (V : ZFCModel.{0}) (B₁ B₂ B₃ j ℓ : V.obj) (R : V.obj → Prop) :=
  ∃ μ η J₁ K Z P F E W q C B N U σ X,
    subtreeCarrier V B₁ B₃ j μ ℓ J₁ K Z P F E W q ∧
    returnCut V C μ ℓ j J₁ K F E W q B N U σ ∧
    V.mem K C ∧ V.sub J₁ (V.app N K) ∧
    V.mem C B₁ ∧ V.mem η B₁ ∧ stageLevel V B₁ η C ∧
    V.Ordinal η ∧ widthGuard V B₁ V.omega η ∧ V.mem μ η ∧ R η ∧
    V.mem B B₂ ∧ V.mem N B₂ ∧ V.mem ℓ B₂ ∧ V.mem J₁ B₂ ∧
    V.Ordinal ℓ ∧ widthGuard V B₂ V.omega ℓ ∧
    V.mem X B₂ ∧ stageLevel V B₂ ℓ X ∧
    V.mem X B₃ ∧ stageLevel V B₃ ℓ X


theorem cutStep.relative {r : V.obj → Prop}
    (step : cutStep V X Q T i ℓ r) : relativeStep V X Q T i ℓ r := by
  obtain ⟨μ,η,I,K,Z,P,F,E,W,q,C,B,N,U,σ,A,t,a,b,u⟩ := step
  exact ⟨μ,η,I,K,Z,P,F,E,W,q,C,B,N,U,σ,A,t,a,b.small,b.cover,u⟩

theorem relativeStep.mapGuard {r₁ r₂ : V.obj → Prop} (h : relativeStep V A B N j ℓ r₁)
    (g : ∀ x, r₁ x → r₂ x) : relativeStep V A B N j ℓ r₂ := by
  obtain ⟨μ,η,I,K,Z,P,F,E,W,q,C,B',N',U',σ',X',
    a,b,c,s,u,v,w,t,y,m,r,z⟩ := h
  exact ⟨μ,η,I,K,Z,P,F,E,W,q,C,B',N',U',σ',X',a,b,c,s,u,v,w,t,y,m,g _ r,z⟩

end IU13B2.Dyadic.InternalTree.Loom
