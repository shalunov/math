import B2SectionLocalExact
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
theorem stagePreparation.localTrim
    (h : Inaccessible V κ) (v : levels V κ H)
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
    (s₃.trimAt h v x o bw kw _ w bs) d

end IU13B2.Dyadic.InternalTree.Loom
