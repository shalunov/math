import B2SectionLocalSection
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
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st n₀ sp in
theorem stagePreparation.localCount
    (rf : rankFloor V κ H ν) (x : V.app L V.empty = V.app H κ)
    (o : V.Ordinal β) (bw : V.mem V.omega β)
    (sub : V.sub (V.app H ν) B)
    (d₁ : representedSegment V T' F' (V.app D n) (V.app Q n) (V.app R n) Z t₀)
    (m₀' : V.mem t₀ T') : stageChart V (V.app Q n) Z t₀ := by
  obtain ⟨W₁,v₁⟩ := rf.levelsOk.restrict rf.high.1.1 rf.below
  rw [rf.levelsOk.agree v₁ rf.high.1.1 (below_top rf.below) (at_top _ _)] at sub
  have nw : V.mem n V.omega := n₀.symm ▸ V.laws.infinity.1.2 _ st.index
  have l := rf.low
  have s := chartSmall.regular l.2.1 l.2.2.1 v₁
  have tr := v₁.trans l.1.1 (at_top _ _)
  have ow := rank_omega_mem l v₁
  have cq := s₃.sectionSmall nw
  obtain ⟨q₀,g,gm,m₀,i₀⟩ := s.stageCount tr ow cq.2 (s.contains cq.1 cq.2).2
  have y {z} (z₀ : V.mem z (V.app W₁ ν)) := (sp.after _ (sub _ z₀)).1
  have z := s₃.sizingAt rf.high rf.levelsOk x o bw nw
  rw [← d₁.level] at z
  have v' := s₃.collapsed.copy.placed.tree.diagram
  have adj := v'.admissible _ _ _ st.earlier nw (.inr (n₀.symm ▸ st.pred.1)) (n₀.symm ▸ st.arrow)
  have inc := v'.ranks _ nw _ (adj.1.2 _ (s₃.full.2 _ st.earlier).1).1
  exact sp.span.returnMap.sectionChart (y ow) sp.selected.high.close.1 inc z
    ⟨y q₀,g,y gm,m₀,i₀⟩ cq.1 d₁.inside d₁.trans m₀' d₁.lift

end IU13B2.Dyadic.InternalTree.Loom
