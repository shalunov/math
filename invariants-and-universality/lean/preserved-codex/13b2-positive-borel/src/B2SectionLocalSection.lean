import B2SectionLocalFloorMap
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
theorem stagePreparation.localSection
    (rf : rankFloor V κ H ν) (x : V.app L V.empty = V.app H κ)
    (o : V.Ordinal β) (bw : V.mem V.omega β)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e J'))
    (a₀' : V.mem (V.app e J') A)
    (ol : V.Ordinal ℓ) (wg : widthGuard V Y V.omega ℓ)
    (z₀ : V.mem Z₀ Y) (low : stageLevel V Y ℓ Z₀)
    (inside : V.mem Z₀ B) (lb : V.sub J' Z₀) :
    V.sub (V.app H ν) Z₀ ∧ ∃ Z t, representedSegment V T' F' (V.app D n) (V.app Q n) (V.app R n) Z t ∧
      V.mem t T' := by
  have h := rf.high
  have v := rf.levelsOk
  have l := sp.record
  have u₁ := st.first
  have u₂ := st.second
  have a := rf.inside u₁.graph.target st.left l.height l.guard l.rank
  have y := rf.inside u₂.graph.target st.right ol wg low
  refine ⟨y,?_⟩
  obtain ⟨W₁,v₁⟩ := v.restrict h.1.1 rf.below
  rw [v.agree v₁ h.1.1 (below_top rf.below) (at_top _ _)] at y
  have sm {z} (zm : V.mem z V.omega) :=
    ((chartSmall.regular rf.low.2.1 rf.low.2.2.1 v₁).contains (s₃.sectionSmall zm).1
      (s₃.sectionSmall zm).2).2
  have kw := st.earlier
  have mw := st.index
  have nw : V.mem n V.omega := n₀.symm ▸ V.laws.infinity.1.2 _ mw
  obtain ⟨W',y₀,g⟩ := u₂.clipped (s₃.clipAt h v x o bw mw) (s₃.segmentClosureAt h v x bw mw)
    l.target ol wg z₀ low (y _ (sm mw))
  have t := sp.span
  have fix := sp.fixesSmall rf a (s₃.sectionSmall kw).1 (s₃.sectionSmall kw).2
  have ar : StageArrow V J k n j := n₀.symm ▸ st.arrow
  have lt : V.atPair I k n := n₀.symm ▸ st.pred.1
  have ac (y : V.obj) := s₃.localOrigin (y:=y) st sp (s₃.localTrim st n₀ sp h v x o bw d) a₀' fix g lb
  obtain ⟨Z,u₀,p₀,r⟩ := s₃.liftRows nw t.returnMap sp.selected.high
    (s₃.margin h v x o bw kw nw lt ar).strict ac
  have bu := s₃.insideBuild h v x o bw kw nw lt ar t.returnMap p₀.inside
  have sub {x} (m₀ : V.mem x Z₀) := (sp.after _ (l.core.target _ inside _ m₀)).1
  have gm := u₁.graph.inside.1
  exact ⟨_,_,p₀,r.install ((sectionSingle.map u₁.graph.arrow.1).image t.forward gm)
    (sectionSingle.map g.1) p₀.lift.1 bu (rowLimit.card rf.low.1 v₁ rf.low.2.1)
    (fun _ w => sub (y _ w)) (sm nw) (sm kw) (sm mw) p₀.inside (t.forward.map.2 _ gm).1 (sub y₀)⟩

end IU13B2.Dyadic.InternalTree.Loom
