import B2SectionLocalContradiction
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


variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V (V.app H ν) Q D R W I J k m j X Y u v₀ c e)
variable (rec₀ : oldRestriction V A W (V.app D k) (V.app D m) (V.app L k) (V.app L (V.succ m)) j
    k m C B N μ ℓ J' K η)
include s₃ st rec₀ in
theorem stagePreparation.excludeOldRestriction
    (rf : rankFloor V κ H ν) (x : V.app L V.empty = V.app H κ)
    (o : V.Ordinal β) (bw : V.mem V.omega β)
    (ww : Inaccessible V ℓ) (bn : V.mem ℓ (V.app α (V.succ m)))
    (om : V.mem E (V.app L m)) (lm : stageLevel V (V.app L m) ℓ E)
    (on₀ : V.mem E (V.app L (V.succ m))) (ln : stageLevel V (V.app L (V.succ m)) ℓ E)
    (wh : V.atPair W m E) : False := by
  have h := rf.high
  have v := rf.levelsOk
  obtain ⟨C',B',N',μ',ℓ',I',K',η',l,i₁,i₂,_,_,_⟩ := s₃.pullRecord st rec₀
    (s₃.segmentClosureAt h v x bw st.earlier) (s₃.segmentClosureAt h v x bw st.index)
  obtain ⟨b,A',T',p,i',g₁,sel,sq,d₀⟩ := s₃.localJoin st l h v x o bw
  have clip := st.first.clip (s₃.clipAt h v x o bw st.earlier)
    (s₃.segmentClosureAt h v x bw st.earlier).1
  have sp := l.correct sel sq d₀ clip
  apply s₃.localImpossible st rfl sp rf x o bw _ _ _ _ om _ on₀ _ wh
  · rw [i₂]
    exact rec₀.span
  · rw [i₂]
    exact rec₀.data.2.2.2.2.2.1
  · rwa [i₁]
  · rwa [i₁]
  · rwa [i₁]
  · rwa [i₁]

end IU13B2.Dyadic.InternalTree.Loom
