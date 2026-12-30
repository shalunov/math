import B2TransferRowMaps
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


abbrev subsetRequest (V : ZFCModel.{0}) :=
  V.obj → V.obj → V.obj → V.obj → Prop

variable {r₀' : subsetRequest V} {g : V.obj}

def subsetProvision (V : ZFCModel.{0}) (X δ : V.obj) (r : subsetRequest V) :=
  ∀ η, V.mem η δ → ∀ A, V.mem A X → stageLevel V X η A → ∀ P, V.mem P A →
    ∀ f, V.mem f X → ∀ g, V.mem g X →
      ∃ b, V.mem b X ∧ V.sub b P ∧ ∀ x, V.mem x P → (V.mem x b ↔ r X f g x)

def subsetFormula (V : ZFCModel.{0}) (r : subsetRequest V) :=
  V.D (fun s => r (s 1) (s 2) (s 3) (s 0)) ∧
    ∀ a b x : Nat, relativeTicket V (fun X s => r X (s a) (s b) (s x))

theorem subsetFormula.provision (h : subsetFormula V r₀') :
    relativeTicket V (fun X s => subsetProvision V X (s 0) r₀') := by
  unfold subsetProvision
  repeat' first | apply h.2 | apply stageLevel.ticket | apply relativeTicket.sub |
    apply relativeTicket.mem | apply relativeTicket.inside | apply relativeTicket.each |
    apply relativeTicket.some | apply relativeTicket.both | apply relativeTicket.imp | apply relativeTicket.iff

theorem ampleCarrier.split (h : ampleCarrier V δ W X) (c : V.isTrans X)
    (z : subsetFormula V r₀') : subsetProvision V X δ r₀' := by
  intro η e A _ p P m f _ g _
  have r := h.base
  have o := h.large.1.1
  have eq := p.agrees c (fun _ b => h.contains _ (r.mono o (at_top _ _) e _ b)) r o e
  rw [eq] at m
  obtain ⟨B,d⟩ := V.cut P (push X (push f (V.env g))) _ z.1
  change ∀ x, V.mem x B ↔ V.mem x P ∧ r₀' X f g x at d
  have sub : V.sub B P := fun _ k => ((d _).mp k).1
  exact ⟨_,h.contains _ (rank_subset_mem r (r.mono o (at_top _ _) e _ m) sub),sub,
    fun _ a => (d _).trans (and_iff_right a)⟩

theorem upperPath.split (p : upperPath V D X j δ W)
    (z : subsetFormula V r₀') : subsetProvision V X δ r₀' := by
  have r : subsetProvision V X (V.app j δ) r₀' :=
    ((innerEmbedding.ofFull p.arrow p.source p.target).read z.provision (V.env δ)
      (fun _ => p.height)).mp (p.root.split p.source z)
  rwa [p.fixed] at r

end IU13B2.Dyadic.InternalTree.Loom
