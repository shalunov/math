import B2SectionEdgeFold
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
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st n₀ sp in
theorem stagePreparation.relativeSupport
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (wo : V.Ordinal (V.app e ℓ)) (ww : widthGuard V (V.app L m) V.omega (V.app e ℓ))
    (bn : V.mem (V.app e ℓ) (V.app α n))
    (om : V.mem E (V.app L m)) (lm : stageLevel V (V.app L m) (V.app e ℓ) E)
    (on₀ : V.mem E (V.app L n)) (ln : stageLevel V (V.app L n) (V.app e ℓ) E) :
    V.Ordinal ℓ ∧ widthGuard V Y V.omega ℓ ∧ ∃ Z₀, V.mem Z₀ Y ∧ stageLevel V Y ℓ Z₀ ∧
      V.app e Z₀ = E ∧ V.mem Z₀ B ∧ V.sub J' Z₀ := by
  subst n
  have t := st.second
  have r := sp.record
  have mw := st.index
  have nw := V.laws.infinity.1.2 _ mw
  have rm := s₃.segmentClosureAt h v x bw mw
  have ry := t.regular rm
  have y₀ := innerEmbedding.ofFull t.lift t.graph.target t.full
  have d : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
    relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  have ol := (y₀.read d (V.env ℓ) (fun _ => r.target)).mpr wo
  change V.Ordinal ℓ at ol
  obtain ⟨Z₀,y,z,_⟩ := ry.2.2.2.1 _ r.target ol
  obtain ⟨a,b₀⟩ := (s₃.segmentBelow h v x o bw mw (t.lift.1.2 _ r.target).1 wo).2 _ om lm
  have q₀ := (stageLevel.image t.lift t.graph.target t.full r.target y).mp z
  have s₄ := rm.2.2.2.1.unique (t.lift.1.2 _ r.target).1 wo (t.lift.1.2 _ y).1 q₀ a b₀
  have wd := ww.smaller (s₃.collapsed.copy.placed.tree.diagram.ranks _ mw _ (s₃.full.2 _ mw).1)
  have wc := (t.pullCut rm y r.target wo wd q₀).2.1
  have g := sp.selected
  have z₁ := s₃.firstRank h v x o bw st.earlier nw st.pred.1 st.arrow bn wo on₀ ln
  obtain ⟨a₀',u₀,q⟩ := sp.imageLevel wo
  have up := g.high.close.2.2.2.1.compare (g.arrow.1.2 _ r.cap).1
    (g.arrow.map_ordinal g.high.trans r.cap r.height) a₀' u₀ q z₁.1 z₁.2
  rw [← s₄] at up
  have clip := t.clip (s₃.clipAt h v x o bw mw) rm.1
  exact ⟨ol,wc,_,y,z,s₄,(t.lift.mem_iff y r.output).mp up,
    clip.seeds t.graph.target r.target ol wc y z r.labels r.core.labels⟩

end IU13B2.Dyadic.InternalTree.Loom
