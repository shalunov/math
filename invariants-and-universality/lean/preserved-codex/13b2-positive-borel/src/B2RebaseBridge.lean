import B2RebaseMaps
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



theorem rebase.seedTable (p : rebase V X Y e A)
    (m : V.mem I X) (z : V.mem E X) (d : V.mem D A)
    (h : V.Map (V.app e E) D (V.power (V.app e I))) :
    V.Map E D (V.power I) := by
  have x := (innerEmbedding.ofFull p.arrow p.source p.target).read (partialTable.ticket V 0 1 2)
    (push E (push D (V.env I)))
    (by rintro (_|_|_); exact z; exact p.source _ p.low _ d; exact m)
  apply partialTable.map
  apply x.mpr
  change partialTable V (V.app e E) (V.app e D) (V.app e I)
  rw [p.fixed _ d]
  exact partialTable.ofMap h

theorem rebase.seedRead (p : rebase V X Y e A)
    (a : V.mem f X) (m : V.mem I X) (z : V.mem E X)
    (h : seedReading V (V.app e f) (V.app e I) (V.app e E)) :
    seedReading V f I E :=
  ((innerEmbedding.ofFull p.arrow p.source p.target).read (seedReading.ticket V 0 1 2)
    (push f (push I (V.env E))) (by rintro (_|_|_); exact a; exact m; exact z)).mpr h

theorem rebase.bridge (p : rebase V X Y e A)
    (r : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (b : V.mem B X) (u : V.mem f X) (l : V.mem I X) (t : V.mem P X)
    (z : V.mem E X) (w : V.mem F X)
    (h : seedBridge V A (V.app e B) (V.app e f) (V.app e I) K Z (V.app e P)
      (V.app e E) (V.app e F)) : seedBridge V A B f I K Z P E F := by
  have m := p.map u b h.arrow.1
  have k₁ := p.eval u m h.arrow.1 h.small
  have g := innerEmbedding.ofFull p.arrow p.source p.target
  have tran : relativeTicket V (fun _ s => V.isTrans (s 0)) := by
    unfold IU16410.Sets.isTrans
    repeat' first | apply relativeTicket.inside | apply relativeTicket.mem
  refine ⟨h.source,(g.read tran (V.env B) (fun _ => b)).mpr h.target,p.elementary u b h.arrow,
    h.small,h.pairs,h.product,earlierProduct.iff.mp ((g.read (earlierProduct.ticket V 0 1)
      (push I (V.env P)) (by rintro (_|_); exact l; exact t)).mpr (earlierProduct.iff.mpr h.labels)),?_,
    p.seedTable l z ?_ h.unary,p.seedTable t w ?_ h.binary,
    p.seedRead u l z h.first,p.seedRead u t w h.second⟩
  · have cov := h.cover
    rw [k₁] at cov
    exact ((g.read (relativeTicket.sub V 0 1) (push I (V.env (V.app f K)))
      (by rintro (_|_); exact l; exact p.source _ b _ (m.2 _ h.small).1))).mpr cov
  · rw [a]
    exact rank_power_mem r v (a ▸ h.small)
  rw [a]
  exact rank_power_mem r v (a ▸ h.pairs)

end IU13B2.Dyadic.InternalTree.Loom
