import B2SpanBoundSigned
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


/-- The closure statement only quantifies over graphs in the ambient
stage. It does not require all exterior subsets of any domain. -/
def ownedClosure (V : ZFCModel.{0}) (T δ o : V.obj) :=
  ∀ η, V.mem η δ → widthGuard V T o η →
    ∀ A, V.mem A T → stageLevel V T η A →
    V.isTrans A ∧ (∀ P, V.mem P A → returnClosed V T A P) ∧
    ∀ κ, V.mem κ η → ∀ K, V.mem K T →
      (∀ x, V.mem x K → ∃ n, V.mem n o ∧ V.Map x n κ) → V.mem K A

theorem ownedClosure.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun T s => ownedClosure V T (s 0) (s 1)) := by
  unfold ownedClosure Sets.isTrans
  repeat' first | apply returnClosed.ticket | apply widthGuard.ticket | apply stageLevel.ticket |
    apply relativeTicket.hit | apply relativeTicket.inside | apply relativeTicket.each |
    apply relativeTicket.map | apply relativeTicket.imp | apply relativeTicket.both |
    apply relativeTicket.mem

theorem ampleCarrier.owned (h : ampleCarrier V δ W D) (t : V.isTrans D) :
    ownedClosure V D δ V.omega := by
  intro η ed g A _ l
  have v := h.base
  have d := h.large
  have a := widthGuard.up d v (ord_mem d.1.1 ed) (v.ordinals d.1.1 (at_top _ _) _ ed)
    (g.narrow h.contains)
  obtain ⟨H₁,v₁⟩ := v.restrict d.1.1 ed
  have eq := l.agrees t (fun _ s => h.contains _ (v.mono d.1.1 (at_top _ _) ed _ s)) v d.1.1 ed
  rw [eq,v.agree v₁ d.1.1 (below_top ed) (at_top _ _)]
  exact ⟨v₁.trans a.1.1 (at_top _ _),fun _ m => returnClosed.rank a v₁ m _,
    fun _ e _ _ r => tuplesLow v₁ a e r⟩

theorem upperPath.owned (p : upperPath V D T i δ W) : ownedClosure V T δ V.omega := by
  have d := p.height
  have x := p.source _ d _ p.root.large.2.1
  have b : ownedClosure V T (V.app i δ) (V.app i V.omega) :=
    ((innerEmbedding.ofFull p.arrow p.source p.target).read (ownedClosure.ticket V)
      (push δ (V.env V.omega)) (by rintro (_|n); exact d; exact x)).mp (p.root.owned p.source)
  rwa [p.fixed,(actual_selected_omega_fixed p.arrow p.source p.target x).1] at b

end IU13B2.Dyadic.InternalTree.Loom
