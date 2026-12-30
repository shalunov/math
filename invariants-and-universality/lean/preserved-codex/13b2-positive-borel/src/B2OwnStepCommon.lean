import B2OwnStepSegment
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.common (d : fiberConstants V X T S₀.K p i) (o : V.Ordinal w)
    (issue : ownedIssuer V Y Q A k w S₀) (m : V.mem η Q)
    (l : stageLevel V Q η A) (g : stageRegular V Q η) (s : segmentTower V Q V.omega) :
    sharedRank V Q T w := by
  obtain ⟨T',i',W',p',e,r,_⟩ := issue.seed
  have z := q₀.path
  have x := z.target
  have y := e.1.trans
  have ox := ord_mem z.root.large.1.1 q₀.low
  have dx : V.mem δ X := z.fixed ▸ (z.arrow.1.2 _ z.height).1
  have mx := x _ dx _ q₀.low
  have h := q₀.elementary d
  obtain ⟨b,c,u,g₀,h₀,r₀⟩ := e.2.localSegment e.1.arrow y e.1.target issue.inner m ox q₀.guard.1 g l
  obtain ⟨b',c',u',g',h',r'⟩ := (q₀.returned d).localSegment h x q₀.target q₀.domain mx ox
    q₀.guard.1 q₀.guard.regular q₀.level
  exact r.across o ((segmentTower.shift e.1.arrow y e.1.target (y _ m _ q₀.guard.1)).mp s)
    ((segmentTower.shift h x q₀.target q₀.chart.omega).mp z.tower.2)
    b c u g₀ b' c' u' g' h₀ r₀ h' r' q₀.bridge.core.width q₀.target
    ((stageTower.shift h x q₀.target q₀.domain).mp z.tower.1)


end IU13B2.Dyadic.InternalTree.Loom
