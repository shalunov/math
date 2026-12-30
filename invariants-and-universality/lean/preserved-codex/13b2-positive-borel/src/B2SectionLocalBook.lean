import B2SectionLocalRootBound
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


theorem chartHull.putCount (c : Count V G₁) :
    ∃ w, ∀ P A T f, chartHull V P A T f → V.mem w A → V.sub G₁ A := by
  by_cases y : ∃ x, V.mem x G₁
  · obtain ⟨w,m,a⟩ := V.onto_of_small c y
    refine ⟨w,?_⟩
    intro P A T f q h x t
    obtain ⟨i,nw,k⟩ := a x t
    rw [← k]
    exact q.entry m h (q.nats _ nw) nw
  exact ⟨V.empty,fun _ _ _ _ _ _ _ t => (y ⟨_,t⟩).elim⟩

structure rootBoundedIssuer (V : ZFCModel.{0})
    (L J W β G₁ k m j C B N μ ℓ J' K η E : V.obj) : Prop where
  record : oldRestriction V G₁ W (V.app L k) (V.app L m) (V.app L k) (V.app L (V.succ m))
    j k m C B N μ ℓ J' K η
  cap : rootBound V L J β k η
  book : rootBound V L J β m B
  source : rootBound V L J β m N
  labels : rootBound V L J β m J'
  high : Inaccessible V ℓ
  newCap : rootBound V L J β (V.succ m) ℓ
  oldLevel : V.mem E (V.app L m) ∧ stageLevel V (V.app L m) ℓ E
  newLevel : V.mem E (V.app L (V.succ m)) ∧ stageLevel V (V.app L (V.succ m)) ℓ E
  support : V.atPair W m E

end IU13B2.Dyadic.InternalTree.Loom
