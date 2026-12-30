import B2SectionGraphSelected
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
variable (lt : V.atPair I k n) (ar : StageArrow V J k n j)
variable (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
variable (a₀' : sameLower s₁ X (V.app j (V.app D k)) b Y (V.app D m) e C μ ℓ η A' T' p i' g₁)
variable (eq : ∀ z, V.mem z X → V.app b z = V.app j (V.app c z))
variable (names : V.mem (V.app e s₁.I) A)

include s₃ kw nw mw lt ar u₁ u₂ a₀' eq names in

theorem stagePreparation.internalLabels
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e s₁.I))
    (v₁ : levels V ν W) (r₁ : V.mem V.omega ν) (r₂ : V.Cofinality ν ν)
    (a : V.sub (V.app W ν) C) (b₀ : V.sub (V.app W ν) s₁.B)
    (o₀ : V.mem θ Y) (o₁ : V.Ordinal θ) (w₀ : widthGuard V Y V.omega θ)
    (w₁ : V.mem Z₀ Y) (le : stageLevel V Y θ Z₀) (q₀ : V.mem (V.app Q m) Z₀)
    (lb : V.sub s₁.I Z₀) (zi : V.sub Z₀ s₁.B)
    (l : representedSegment V T' g₁ (V.app D n) (V.app Q n) (V.app R n) Z t₀) :
    V.mem t₀ T' := by
  have g := a₀'.span
  have r := s₃.collapsed.copy.placed.tree
  have ar₀ := innerEmbedding.ofFull (r.diagram.admissible _ _ _ kw nw (.inr lt) ar)
    (r.diagram.ranks _ kw) (r.diagram.ranks _ nw)
  have u₃ := (ar₀.read (sectionBuild.bounded V 0) (V.env (V.app D k))
    (fun _ => (s₃.full.2 _ kw).1)).mp (s₃.buildAt h v x o bw kw)
  have u₄ := (g.returnMap.read (sectionBuild.ticket V) (V.env Z) (fun _ => l.inside)).mpr u₃
  have c₀ := chartSmall.regular r₁ r₂ v₁
  have r₀ := rowLimit.card r₂.1 v₁ r₁
  have sm {n} (nw : V.mem n V.omega) :=
    (c₀.contains (s₃.sectionSmall nw).1 (s₃.sectionSmall nw).2).2
  obtain ⟨H',y,z⟩ := u₂.clipped (s₃.clipAt h v x o bw mw) (s₃.segmentClosureAt h v x bw mw)
    o₀ o₁ w₀ w₁ le q₀
  have fx := a₀'.fixesSmall c₀ (v₁.trans r₂.1.1 (at_top _ _))
    (v₁.ordinals r₂.1.1 (at_top _ _) _ r₁) a (s₃.sectionSmall kw).1 (s₃.sectionSmall kw).2
  have val : ∀ l, V.mem l A → V.mem l (V.app e s₁.I) → V.atPair H' (V.app f l) (V.app v₀ (V.app f l)) := by
    intro l la ls
    have b₁ := a₀'.data.selected.names
    have ld := u₂.full _ (u₂.lift.1.2 _ b₁).1 _ ls
    obtain ⟨m₂,y₂⟩ := s₃.pulled mw u₂ la ld
    have l₀ := (u₂.lift.mem_iff m₂ b₁).mp (by rwa [y₂])
    have q₁ := (s₃.touch mw la).mpr ld
    exact z.2 _ q₁ _ (lb _ l₀) (u₂.graph.arrow.1.2 _ q₁).2
  have q := s₃.labelRows kw nw mw lt ar u₁ u₂ a₀' eq names l
    (s₃.spanImage kw nw lt ar u₁ a₀' eq h v x o bw d) fx val
  have gm := u₁.graph.inside.1
  exact q.install ((sectionSingle.map u₁.graph.arrow.1).image g.forward gm)
    (sectionSingle.map z.1) l.lift.1 u₄ r₀ (fun _ y => (a₀'.after _ (b₀ _ y)).1)
    (sm nw) (sm kw) (sm mw) l.inside (g.forward.map.2 _ gm).1 (a₀'.after _ (zi _ y)).1

end IU13B2.Dyadic.InternalTree.Loom
