import B2OwnedEncode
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


def ownedShrink (V : ZFCModel.{0}) (X δ o : V.obj) :=
  ∀ η, V.mem η δ → widthGuard V X o η →
    ∀ A, V.mem A X → stageLevel V X η A → ∀ K, V.mem K A →
    ∀ b, V.mem b X → ∀ C, V.mem C X → V.Map b o C →
      ownedBatch V X o K b → ownedDiagram V X o K b A

theorem ownedShrink.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun T s => ownedShrink V T (s 0) (s 1)) := by
  unfold ownedShrink
  repeat' first | apply ownedDiagram.ticket | apply ownedBatch.ticket |
    apply widthGuard.ticket | apply stageLevel.ticket | apply relativeTicket.map |
    apply relativeTicket.inside | apply relativeTicket.each | apply relativeTicket.imp

theorem ampleCarrier.shrink (h : ampleCarrier V δ W X) (t : V.isTrans X) :
    ownedShrink V X δ V.omega := by
  intro η e g A _ l
  have d := h.large
  have v := h.base
  have a := widthGuard.up d v (ord_mem d.1.1 e) (v.ordinals d.1.1 (at_top _ _) _ e)
    (g.narrow h.contains)
  obtain ⟨H₁,v₁⟩ := v.restrict d.1.1 e
  have eq := l.agrees t (fun _ s => h.contains _ (v.mono d.1.1 (at_top _ _) e _ s)) v d.1.1 e
  rw [eq,v.agree v₁ d.1.1 (below_top e) (at_top _ _)]
  exact fun _ m _ _ _ c l' => h.encode e a v₁ m (fixedMapUp (t _ c) l')

theorem upperPath.shrink (p : upperPath V D T i δ W) : ownedShrink V T δ V.omega := by
  have d := p.height
  have x := p.source _ d _ p.root.large.2.1
  have b : ownedShrink V T (V.app i δ) (V.app i V.omega) :=
    ((innerEmbedding.ofFull p.arrow p.source p.target).read (ownedShrink.ticket V)
      (push δ (V.env V.omega)) (by rintro (_|n); exact d; exact x)).mp (p.root.shrink p.source)
  rwa [p.fixed,(actual_selected_omega_fixed p.arrow p.source p.target x).1] at b

end IU13B2.Dyadic.InternalTree.Loom
