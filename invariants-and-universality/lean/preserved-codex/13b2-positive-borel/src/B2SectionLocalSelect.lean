import B2SectionLocalRecords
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
variable (st : readingStop V W₀ Q D R W I J k m j X Y u v₀ c e)
variable (rec₀ : oldRestriction V A W (V.app D k) (V.app D m) (V.app L k) (V.app L (V.succ m)) j
    k m C B N μ ℓ J' K η)
include s₃ st rec₀ in
theorem stagePreparation.pullRecord
    (rk : regularClosure V (V.app D k) V.omega) (rm : regularClosure V (V.app D m) V.omega) :
    ∃ C' B' N' μ' ℓ' I' K' η', lowerRecord V X Y c e j C' B' N' μ' ℓ' I' K' η' ∧
      V.app e ℓ' = ℓ ∧ V.app e I' = J' ∧ V.app c C' = C ∧ V.app c μ' = μ ∧ V.app c η' = η := by
  obtain ⟨ca,ba,ha,ma,la,ia,ka,ea⟩ := rec₀.data
  obtain ⟨cx,ex⟩ := rec₀.early
  obtain ⟨by',hy,ly,iy⟩ := rec₀.late
  have a := st.first
  have b := st.second
  have f₀ {x} (z : V.mem x A) (d : V.mem x (V.app D k)) := s₃.pulled st.earlier a z d
  have g₀ {x} (z : V.mem x A) (d : V.mem x (V.app D m)) := s₃.pulled st.index b z d
  obtain ⟨lC,jC⟩ := f₀ ca cx
  obtain ⟨lη,jη⟩ := f₀ ea ex
  obtain ⟨lμ,jμ⟩ := f₀ ma (a.full _ cx _ rec₀.core.critical)
  obtain ⟨lK,jK⟩ := f₀ ka (a.full _ cx _ rec₀.core.domain)
  obtain ⟨lB,jB⟩ := g₀ ba by'
  obtain ⟨lh,jh⟩ := g₀ ha hy
  obtain ⟨lℓ,jℓ⟩ := g₀ la ly
  obtain ⟨lI,jI⟩ := g₀ ia iy
  have pr : ∀ Z, V.mem k m → V.atPair W k Z → V.mem (V.app c (V.app u (V.app f C))) Z ∧
      V.isTrans Z := by rw [jC]; exact rec₀.prior
  obtain ⟨cc,ce,z⟩ := st.shared lC pr
  have fμ := (a.lift.mem_iff lμ lC).mp (by rw [jμ,jC]; exact rec₀.core.critical)
  have fK := (a.lift.mem_iff lK lC).mp (by rw [jK,jC]; exact rec₀.core.domain)
  have co := b.restrictIssuer (b.regular rm) cc lB lh (b.graph.target _ cc _ fμ)
    lℓ lI (b.graph.target _ cc _ fK) (by
      rw [← ce,jC,jB,jh,← z _ fμ,jμ,jℓ,jI,← z _ fK,jK]
      exact rec₀.core)
  obtain ⟨o,w,t⟩ := a.pullCut rk lC lη (by rw [jη]; exact rec₀.height)
    (by rw [jη]; exact rec₀.guard) (by rw [jη,jC]; exact rec₀.rank)
  have a₀ := st.restriction lC pr lh co.graph lB (by rw [jC,jh]; exact rec₀.graph)
  exact ⟨_,_,_,_,_,_,_,_,⟨co,lC,lη,o,w,t,(a.lift.mem_iff lμ lη).mp
    (by rw [jμ,jη]; exact rec₀.bound),lB,lI,lℓ,lh,(by rw [jC,jB]; exact rec₀.image),a₀⟩,
    jℓ,jI,jC,jμ,jη⟩

end IU13B2.Dyadic.InternalTree.Loom
