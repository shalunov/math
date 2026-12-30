import B2SectionLocalSelect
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
variable (lr : lowerRecord V X Y c e j C B N μ ℓ J' K η)
include s₃ st lr in
theorem stagePreparation.localJoin
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β) :
    ∃ b A' T' p i' g₁, selectedSupport V X (V.app j (V.app D k)) b K Y (V.app D m) e J' ℓ ∧
      (∀ z, V.mem z X → V.app b z = V.app j (V.app c z)) ∧
      comparedSpan V X (V.app j (V.app D k)) b K J' e A' T' p i' g₁ := by
  have d := s₃.collapsed.copy.placed.tree.diagram
  have kw := st.earlier
  have nw := V.laws.infinity.1.2 _ st.index
  have old := d.admissible _ _ _ kw nw (.inr st.pred.1) st.arrow
  obtain ⟨l,el,y⟩ := fixedRestrict old (d.ranks _ kw) (d.ranks _ nw) (s₃.full.2 _ kw).1
  have a := st.first
  have t := st.second
  obtain ⟨b,q,r⟩ := actual_elementary_composition a.lift el
  have j₀ (z) (p : V.mem z X) : V.app b z = V.app j (V.app c z) :=
    (r _ p).trans (y _ (a.lift.1.2 _ p).1)
  have sx := (s₃.strictAt h v x o bw kw).pull
    (innerEmbedding.ofFull a.lift a.graph.target a.full) a.graph.inside.1
  have g := a.generators (s₃.generatorsAt h v x o bw kw)
  have sy := t.regular (s₃.segmentClosureAt h v x bw st.index)
  have g₀ := lr.core
  have km := sx.trans _ lr.cut _ g₀.domain
  have sel : selectedSupport V X (V.app j (V.app D k)) b K Y (V.app D m) e J' ℓ := by
    refine ⟨sx,s₃.strictImage h v x o bw kw nw st.pred.1 st.arrow,q,km,
      sx.smallLabels g lr.cap lr.height lr.guard lr.cut lr.rank g₀.domain,
      g₀.pure,sy.lists t.graph.target,t.full,t.lift,lr.labels,g₀.labels,?_⟩
    intro z az
    rw [j₀ _ km,lr.agrees _ g₀.domain]
    exact (t.lift.mem_iff (t.graph.target _ lr.labels _ az)
      (t.graph.target _ lr.output _ (g₀.graph.2 _ g₀.domain).1)).mpr (g₀.cover _ az)
  obtain ⟨_,_,_,_,_,s⟩ := sel.compare g (fun φ => a.short (s₃.chooseAt h v x o bw kw φ))
  exact ⟨_,_,_,_,_,_,sel,j₀,s⟩

end IU13B2.Dyadic.InternalTree.Loom
