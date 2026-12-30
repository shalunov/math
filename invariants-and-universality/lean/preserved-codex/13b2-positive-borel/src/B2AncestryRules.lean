import B2AncestryIdentity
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

def pathStep (V : ZFCModel.{0}) (ω₁ L D E J i k f : V.obj) :=
  V.mem i ω₁ ∧ V.mem k ω₁ ∧ ∃ X Y, V.atPair L i X ∧ V.atPair L k Y ∧
    internalElementary V ω₁ X Y f ∧
    ((i = k ∧ ∀ x, V.mem x X → V.atPair f x x) ∨
      ∃ n j u v, V.mem n ω₁ ∧ k = V.succ n ∧ V.atPair D n j ∧ V.atPair E n v ∧
        StageArrow V J i j u ∧
        ∀ x y z, V.mem x X → V.atPair u x y → V.atPair v y z → V.atPair f x z)

def closeSteps (V : ZFCModel.{0}) (ω₁ L D E J : V.obj) :=
  ∀ i k f, pathStep V ω₁ L D E J i k f → StageArrow V J i k f

def everyPath (V : ZFCModel.{0}) (ω₁ L D E i k f : V.obj) :=
  ∀ J, closeSteps V ω₁ L D E J → StageArrow V J i k f

theorem pathStep.definable (V : ZFCModel.{0}) (w l d e j i k f : Nat) :
    V.D (fun s => pathStep V (s w) (s l) (s d) (s e) (s j) (s i) (s k) (s f)) := by
  unfold pathStep StageArrow
  repeat' first | apply move_elementary | apply ZFCModel.D.some | apply ZFCModel.D.both | sets16410

theorem closeSteps.definable (V : ZFCModel.{0}) (w l d e j : Nat) :
    V.D (fun s => closeSteps V (s w) (s l) (s d) (s e) (s j)) := by
  unfold closeSteps
  repeat' apply ZFCModel.D.every
  apply ZFCModel.D.imp
  · apply pathStep.definable
  unfold StageArrow
  sets16410

theorem everyPath.definable (V : ZFCModel.{0}) (w l d e i k f : Nat) :
    V.D (fun s => everyPath V (s w) (s l) (s d) (s e) (s i) (s k) (s f)) := by
  unfold everyPath
  apply ZFCModel.D.every
  apply ZFCModel.D.imp
  · apply closeSteps.definable
  unfold StageArrow
  sets16410

theorem pathStep.mono (p : pathStep V ω₁ L D E J i k f)
    (q : ∀ a b g, StageArrow V J a b g → StageArrow V J₁ a b g) :
    pathStep V ω₁ L D E J₁ i k f := by
  obtain ⟨m,n,X,Y,x,y,h,u⟩ := p
  refine ⟨m,n,_,_,x,y,h,?_⟩
  rcases u with r|⟨_,_,_,_,n,e,p₁,p₂,a,b⟩
  · exact .inl r
  exact .inr ⟨_,_,_,_,n,e,p₁,p₂,q _ _ _ a,b⟩

end IU13B2.Dyadic.InternalTree.Loom
