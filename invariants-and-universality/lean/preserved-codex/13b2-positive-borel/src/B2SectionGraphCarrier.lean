import B2SectionGraphLabels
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


variable {s₁ : returnData V} {C C' M₁ M₂ : V.obj}

theorem stagePreparation.countedLabels
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j)
    (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
    (l₀ : s₁.base C μ ℓ) (cm : V.mem C X) (cm' : V.mem s₁.B Y) (im : V.mem s₁.I Y)
    (em : V.mem η X) (oη : V.Ordinal η) (we : widthGuard V X V.omega η) (le : stageLevel V X η C)
    (img : V.app j (V.app c C) = V.app e s₁.B)
    (labels : V.mem (V.app e s₁.I) A)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e s₁.I))
    (v₁ : levels V ν W) (r₁ : V.mem V.omega ν) (r₂ : V.Cofinality ν ν)
    (l₁ : V.sub (V.app W ν) C) (l₂ : V.sub (V.app W ν) Z₀)
    (o₀ : V.mem θ Y) (o₁ : V.Ordinal θ) (w₀ : widthGuard V Y V.omega θ)
    (w₁ : V.mem Z₀ Y) (le₀ : stageLevel V Y θ Z₀)
    (lb : V.sub s₁.I Z₀) (zi : V.sub Z₀ s₁.B)
    (agree : ∀ z, V.mem z C → V.app j (V.app c z) = V.app e (V.app s₁.f z)) :
    ∃ b A' T' p i' g₁ Z t, (∀ z, V.mem z X → V.app b z = V.app j (V.app c z)) ∧
      sameLower s₁ X (V.app j (V.app D k)) b Y (V.app D m) e C μ ℓ η A' T' p i' g₁ ∧
      representedSegment V T' g₁ (V.app D n) (V.app Q n) (V.app R n) Z t ∧
      stageChart V (V.app Q n) Z t ∧
      ∀ x, V.mem x (V.app Q n) → V.mem (V.app (V.app R n) x) (V.app e s₁.B) →
        V.mem x (V.app Q m) ∧ V.mem (V.app v₀ x) s₁.B ∧ V.app t x = V.app v₀ x := by
  obtain ⟨b,A',T',p,i',g₁,Z,t,eq,r,d₁,d₂⟩ := s₃.successorSegment h v x o bw kw nw mw lt a u₁ u₂ l₀
    cm cm' im em oη we le img labels d agree
  have m := s₃.internalLabels kw nw mw lt a u₁ u₂ r eq labels h v x o bw d
    v₁ r₁ r₂ l₁ (fun _ z => zi _ (l₂ _ z)) o₀ o₁ w₀ w₁ le₀
    (l₂ _ ((chartSmall.regular r₁ r₂ v₁).contains (s₃.sectionSmall mw).1
      (s₃.sectionSmall mw).2).2) lb zi d₁
  have w := chartSmall.regular r₁ r₂ v₁
  have tr := v₁.trans r₂.1.1 (at_top _ _)
  have ow := v₁.ordinals r₂.1.1 (at_top _ _) _ r₁
  have cq := s₃.sectionSmall nw
  obtain ⟨q₀,g,gm,m₀,i₀⟩ := w.stageCount tr ow cq.2 (w.contains cq.1 cq.2).2
  have sub {z} (z₀ : V.mem z (V.app W ν)) := (r.after _ (zi _ (l₂ _ z₀))).1
  have s' := s₃.sizingAt h v x o bw nw
  rw [← d₁.level] at s'
  have v' := s₃.collapsed.copy.placed.tree.diagram
  have adj := v'.admissible _ _ _ kw nw (.inr lt) a
  have inc := v'.ranks _ nw _ (adj.1.2 _ (s₃.full.2 _ kw).1).1
  have u' := r.span.returnMap.sectionChart (sub ow) r.data.selected.high.close.1 inc s'
    ⟨sub q₀,g,sub gm,m₀,i₀⟩ cq.1 d₁.inside d₁.trans m d₁.lift
  exact ⟨_,_,_,_,_,_,_,_,eq,r,d₁,u',d₂⟩

end IU13B2.Dyadic.InternalTree.Loom
