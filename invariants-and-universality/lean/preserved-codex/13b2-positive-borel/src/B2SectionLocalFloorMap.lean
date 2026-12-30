import B2SectionLocalLift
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


variable {C J' : V.obj}
variable (sp : localSpan V X Y D Z c e j C B N μ ℓ J' K η b A' T' p i' F')
include sp in
theorem localSpan.fixesSmall (r : rankFloor V κ H ν)
    (z : V.sub (V.app H ν) C) (td : V.isTrans Q) (d : Count V Q) :
    ∀ x, V.mem x Q → V.app i' x = x := by
  obtain ⟨W,h⟩ := r.levelsOk.restrict r.high.1.1 r.below
  rw [r.levelsOk.agree h r.high.1.1 (below_top r.below) (at_top _ _)] at z
  have l := r.low
  have c₀ := chartSmall.regular l.2.1 l.2.2.1 h
  have s := c₀.contains td d
  have v := sp.record
  obtain ⟨g,e₀,q⟩ := sp.span.strict.restrict sp.span.forward v.cut
  rw [sp.image] at e₀
  intro x m
  obtain ⟨p,w,a⟩ := V.onto_of_small d ⟨_,m⟩
  have ω₀ := rank_omega_mem l h
  have u₀ := c₀.map (V.refl_bound _) (h.trans l.1.1 (at_top _ _) _ ω₀) w s.1
  rw [← q _ (z _ (s.1 _ m))]
  exact (chartCountableFixed e₀ v.core.source v.core.target (z _ ω₀) (z _ s.2)
    (z _ u₀) w a td).2 _ m

theorem stagePreparation.insideBuild
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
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
      (fun _ => (s₃.full.2 _ kw).1)).mp (s₃.buildAt h v x o bw kw))

end IU13B2.Dyadic.InternalTree.Loom
