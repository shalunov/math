import B2TransferRowSuccessor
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


abbrev rowRequest (V : ZFCModel.{0}) :=
  V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → Prop

variable {r₀' : rowRequest V}

def rowProvision (V : ZFCModel.{0}) (X δ : V.obj) (r : rowRequest V) :=
  ∀ η, V.mem η δ → ∀ A, V.mem A X → stageLevel V X η A → ∀ P, V.mem P A →
    ∀ f, V.mem f X → ∀ g, V.mem g X → ∀ h, V.mem h X → ∀ i, V.mem i X →
    (∀ x, V.mem x P → ∃ y, V.mem y X ∧ r X f g h i x y) →
      ∃ b, V.mem b X ∧ nativeMap V X P b ∧
        ∀ x, V.mem x P → ∃ y, V.mem y X ∧ V.atPair b x y ∧ r X f g h i x y

def requestFormula (V : ZFCModel.{0}) (r : rowRequest V) :=
  V.D (fun s => r (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1)) ∧
    ∀ a b c d x y : Nat, relativeTicket V (fun X s =>
      r X (s a) (s b) (s c) (s d) (s x) (s y))

theorem requestFormula.provision (h : requestFormula V r₀') :
    relativeTicket V (fun X s => rowProvision V X (s 0) r₀') := by
  unfold rowProvision
  repeat' first | apply h.2 | apply stageLevel.ticket | apply nativeMap.ticket |
    apply relativeTicket.atPair | apply relativeTicket.inside | apply relativeTicket.each |
    apply relativeTicket.some | apply relativeTicket.both | apply relativeTicket.imp

theorem ampleCarrier.provision (h : ampleCarrier V δ W X) (c : chartLists V X)
    (z : requestFormula V r₀') : rowProvision V X δ r₀' := by
  intro η e A _ p P m f _ g _ a _ i _ v
  have r := h.base
  have o := h.large.1.1
  have eq := p.agrees c.trans (fun _ b => h.contains _ (r.mono o (at_top _ _) e _ b)) r o e
  rw [eq] at m
  obtain ⟨R,d⟩ := V.relate P X (push X (push f (push g (push a (V.env i)))))
    (fun s => r₀' (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) z.1
  change V.Rel P X R (r₀' X f g a i) at d
  obtain ⟨b,l,u⟩ := select d v
  have w := (h.stocks _ (r.mono o (at_top _ _) e _ m)).rows (fun _ t => t) l
  exact ⟨_,w,c.mapRange w l,fun _ t => ⟨_,(l.2 _ t).1,(l.2 _ t).2,u _ t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
