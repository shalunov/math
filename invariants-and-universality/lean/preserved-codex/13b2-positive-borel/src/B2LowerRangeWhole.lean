import B2LowerRangePlace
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

include s₃ kw nw lt ar u₁ a₀' eq in
theorem stagePreparation.spanImage
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e s₁.I)) :
    NominalSpan V (V.app D k) (V.app j (V.app D k)) j (V.app e s₁.I) := by
  have r := a₀'.data
  have s' := r.selected
  have t := r.lower.bridge
  have z := r.agrees _ t.small
  rw [eq _ s'.domain] at z
  have sub := (s'.image.sub_iff s'.issuer.trans s'.target s'.names
    (s'.issuer.trans _ r.target _ (t.arrow.1.2 _ t.small).1)).mpr t.cover
  rw [← z] at sub
  have bs : boundedStock V (V.app D k) (V.app c s₁.K) := by
    have g : relativeTicket V (fun X s => boundedStock V X (s 0)) := by
      unfold boundedStock
      apply relativeTicket.some
      apply relativeTicket.both
      · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
      repeat' first | apply relativeTicket.some | apply relativeTicket.map |
        apply foldInj.ticket | apply relativeTicket.both
    exact ((innerEmbedding.ofFull u₁.lift u₁.graph.target u₁.full).read g
      (V.env s₁.K) (fun _ => s'.domain)).mp s'.small
  have da := s₃.collapsed.copy.placed.tree.diagram
  have t₀ := da.admissible _ _ _ kw nw (.inr lt) ar
  have g := (u₁.lift.1.2 _ s'.domain).1
  exact regularSpan t₀ (da.ranks _ kw) (da.ranks _ nw) (s₃.full.2 _ kw).1 u₁.full g sub
    (s₃.trimAt h v x o bw kw _ g bs) d

end IU13B2.Dyadic.InternalTree.Loom
