import B2TallSpan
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


section
variable {C J' : V.obj}
variable (sp : localSpan V X Y D Z c e j C B N μ ℓ J' K η b A' T' p i' F')
theorem stagePreparation.insideBuildAtCard
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (ar : StageArrow V J k n j)
    (g : innerEmbedding V T' (V.app j (V.app D k)) F') (m : V.mem Z T') :
    sectionBuild V T' := by
  have r := s₃.collapsed.copy.placed.tree
  have a := innerEmbedding.ofFull (r.diagram.admissible _ _ _ kw nw (.inr lt) ar)
    (r.diagram.ranks _ kw) (r.diagram.ranks _ nw)
  exact (g.read (sectionBuild.ticket V) (V.env Z) (fun _ => m)).mpr
    ((a.read (sectionBuild.bounded V 0) (V.env (V.app D k))
      (fun _ => (s₃.full.2 _ kw).1)).mp (s₃.buildAtAtCard h v x o bw kw))
end

section
variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V W₀ Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st n₀ sp in
theorem stagePreparation.localTrimAtCard
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e J')) :
    NominalSpan V (V.app D k) (V.app j (V.app D k)) j (V.app e J') := by
  subst n
  have t := sp.selected
  have a := st.first
  have i := sp.record
  have q := i.core
  have g : relativeTicket V (fun X s => boundedStock V X (s 0)) := by
    unfold boundedStock
    apply relativeTicket.some
    apply relativeTicket.both
    · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
    repeat' first | apply relativeTicket.some | apply relativeTicket.map |
      apply foldInj.ticket | apply relativeTicket.both
  have bs := ((innerEmbedding.ofFull a.lift a.graph.target a.full).read g
    (V.env K) (fun _ => t.domain)).mp t.small
  have z := i.agrees _ q.domain
  have sub := (t.image.sub_iff t.issuer.trans t.target t.names
    (t.issuer.trans _ i.output _ (q.graph.2 _ q.domain).1)).mpr q.cover
  rw [← z] at sub
  have da := s₃.collapsed.copy.placed.tree.diagram
  have kw := st.earlier
  have nw := V.laws.infinity.1.2 _ st.index
  have t₀ := da.admissible _ _ _ kw nw (.inr st.pred.1) st.arrow
  have w := (a.lift.1.2 _ t.domain).1
  exact regularSpan t₀ (da.ranks _ kw) (da.ranks _ nw) (s₃.full.2 _ kw).1 a.full w sub
    (s₃.trimAtAtCard h v x o bw kw _ w bs) d
end

section
variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V (V.app H ν) Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st n₀ sp in
theorem stagePreparation.localCountAtCard
    (rf : cardinalFloor V κ H ν) (x : V.app L V.empty = V.app H κ)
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
  have z := s₃.sizingAtAtCard rf.high rf.levelsOk x o bw nw
  rw [← d₁.level] at z
  have v' := s₃.collapsed.copy.placed.tree.diagram
  have adj := v'.admissible _ _ _ st.earlier nw (.inr (n₀.symm ▸ st.pred.1)) (n₀.symm ▸ st.arrow)
  have inc := v'.ranks _ nw _ (adj.1.2 _ (s₃.full.2 _ st.earlier).1).1
  exact sp.span.returnMap.sectionChart (y ow) sp.selected.high.close.1 inc z
    ⟨y q₀,g,y gm,m₀,i₀⟩ cq.1 d₁.inside d₁.trans m₀' d₁.lift
end

section
variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V (V.app H ν) Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st n₀ sp in
theorem stagePreparation.localSectionAtCard
    (rf : cardinalFloor V κ H ν) (x : V.app L V.empty = V.app H κ)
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
  obtain ⟨W',y₀,g⟩ := u₂.clipped (s₃.clipAtAtCard h v x o bw mw) (s₃.segmentClosureAtAtCard h v x bw mw)
    l.target ol wg z₀ low (y _ (sm mw))
  have t := sp.span
  have fix := sp.fixesSmallAtCard rf a (s₃.sectionSmall kw).1 (s₃.sectionSmall kw).2
  have ar : StageArrow V J k n j := n₀.symm ▸ st.arrow
  have lt : V.atPair I k n := n₀.symm ▸ st.pred.1
  have ac (y : V.obj) := s₃.localOrigin (y:=y) st sp (s₃.localTrimAtCard st n₀ sp h v x o bw d) a₀' fix g lb
  obtain ⟨Z,u₀,p₀,r⟩ := s₃.liftRows nw t.returnMap sp.selected.high
    (s₃.marginAtCard h v x o bw kw nw lt ar).strict ac
  have bu := s₃.insideBuildAtCard h v x o bw kw nw lt ar t.returnMap p₀.inside
  have sub {x} (m₀ : V.mem x Z₀) := (sp.after _ (l.core.target _ inside _ m₀)).1
  have gm := u₁.graph.inside.1
  exact ⟨_,_,p₀,r.install ((sectionSingle.map u₁.graph.arrow.1).image t.forward gm)
    (sectionSingle.map g.1) p₀.lift.1 bu (rowLimit.card rf.low.1 v₁ rf.low.2.1)
    (fun _ w => sub (y _ w)) (sm nw) (sm kw) (sm mw) p₀.inside (t.forward.map.2 _ gm).1 (sub y₀)⟩
end

section
variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V W₀ Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st sp in
theorem stagePreparation.localTransferAtCard
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β) (ol : V.Ordinal ℓ) :
    V.mem ℓ T' ∧ smallTransfer V T' ℓ Y := by
  have t := sp.span
  have r := sp.record
  have a := r.core
  have v₀' := st.first.limitAt (s₃.limitAtAtCard h v x o bw st.earlier)
    (s₃.segmentClosureAtAtCard h v x bw st.earlier).1 _ r.cap r.height r.guard
  obtain ⟨u',u₀,mu⟩ := v₀' _ r.bound
  obtain ⟨y,y₀,uy⟩ := v₀' _ u₀
  have tx := st.first.graph.target
  have sq := r.rank.square r.height tx r.cap mu uy y₀
  have s := (t.forward.read (stageSquare.ticket V 0 1)
    (push μ (V.env C)) (by rintro (_|n); exact tx _ r.cut _ a.critical; exact r.cut)).mp sq
  change stageSquare V T' (V.app i' μ) (V.app i' C) at s
  rw [sp.before _ a.critical,sp.image] at s
  have l := (sp.after _ a.width).1
  have c₁ := st.second
  have q : stageSquare V T' ℓ Y := fun _ m g => c₁.graph.target _ r.output _ (s _ m (g.enlarge a.jump))
  have h₀ := s₃.collapsed.copy.placed.tree.diagram
  have h₁ := V.laws.infinity.1.2 _ st.index
  have a₀' := innerEmbedding.ofFull (h₀.admissible _ _ _ st.earlier h₁ (.inr st.pred.1) st.arrow)
    (h₀.ranks _ st.earlier) (h₀.ranks _ h₁)
  have enc := (a₀'.read (stageEncoder.bounded V 0) (V.env (V.app D k))
    (fun _ => (s₃.full.2 _ st.earlier).1)).mp (s₃.encoderAtCard h v x bw st.earlier)
  have enc₀ := (t.returnMap.read (stageEncoder.ticket V) (V.env ℓ) (fun _ => l)).mpr enc
  have dec := (stageDecoder.shift c₁.lift c₁.graph.target c₁.full c₁.graph.inside.1).mpr
    (s₃.decoderAtCard h v x bw st.index)
  exact ⟨l,q.small ol l r.target enc₀ dec⟩
end

end IU13B2.Dyadic.InternalTree.Loom
