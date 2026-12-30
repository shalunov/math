import B2StrictCopyGeneratorForm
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


def segmentSeed (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ θ, V.mem θ X → V.Ordinal θ → V.mem w θ → stageRegular V X θ →
    ∀ D, V.mem D X → stageLevel V X θ D → seedGenerators V D

theorem segmentSeed.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X s => segmentSeed V X (s 0)) := by
  unfold segmentSeed
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply seedGenerators.bounded | apply stageLevel.ticket | apply stageRegular.ticket |
    apply relativeTicket.imp | apply relativeTicket.each | apply relativeTicket.mem

theorem segmentSeed.image (h : Inaccessible V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentSeed V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := rank_omega_mem h v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentSeed.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D _ d
  have l := stageLevel.root h v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  rw [stageLevel.identify h v l d,v.agree y h.1.1 (below_top l) (at_top _ _)]
  exact seedGenerators.limit (rowLimit.card (stageRegular.rank h v m o r).1 y a)

theorem stagePreparation.generatorsAt (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (nw : V.mem n V.omega) : seedGenerators V (V.app D n) := by
  have c := s₃.collapsed
  have r := c.copy.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j,v'⟩ := r.diagram.arrow _ _ z nw (r.root _ nw)
  have e := r.diagram.admissible _ _ _ z nw (r.root _ nw) v'
  rw [x] at e
  have a := c.original.1.2.1 _ nw
  have d := s₃.full.2 _ nw
  exact segmentSeed.image h v e (r.diagram.ranks _ nw) _ a.1 a.2 (s₃.aboveWidth nw o bw)
      (c.original.2 _ nw).1 _ d.1 d.2.1

theorem stageMediator.generators (s₁ : stageMediator V Q Y D v π c)
    (f : seedGenerators V D) : seedGenerators V Y :=
  ((innerEmbedding.ofFull s₁.lift s₁.graph.target s₁.full).read
    (seedGenerators.ticket V) (V.env v) (fun _ => s₁.graph.inside.1)).mpr f

theorem strictCarrier.smallLabels (h : strictCarrier V X) (g : seedGenerators V X)
    (m : V.mem k X) (o : V.Ordinal k) (w : widthGuard V X V.omega k)
    (b : V.mem A X) (l : stageLevel V X k A) (p : V.mem K A) :
    boundedStock V X K := by
  obtain ⟨C,c,f,t,_,i,u,r,z⟩ := h.close.2.2.1 _ m o w
  have eq := h.close.2.2.2.1.unique m o c f b l
  subst C
  exact (g _ (h.trans _ b _ p)).2.2 _ c (t _ p) _ m _ u r z o

end IU13B2.Dyadic.InternalTree.Loom
