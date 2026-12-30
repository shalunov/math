import B2OwnAgreeSpan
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
theorem ownedQuotient.returned (d : fiberConstants V X T S₀.K p i) :
    returnCut V A k w i S₀.I S₀.K S₀.E S₀.F L p S₀.B S₀.f S₀.L S₀.q := by
  have c := q₀.bridge.core
  exact ⟨c.source,c.target,q₀.bridge.arrow,(q₀.levelImage d).symm,
    fun _ z => (q₀.diagonalAgree d z).symm,q₀.bridge.fixed,c.jump,c.span,
    q₀.bridge.short,q₀.includes,fun _ z => (q₀.agree d z).symm⟩

include q₀ in
theorem ownedQuotient.issued (d : fiberConstants V X T S₀.K p i) :
    issuedRestriction V X T i k w S₀.I S₀.K := by
  have c := q₀.bridge.core
  have b := (d.1.2 _ q₀.domain).1
  rw [q₀.levelImage d] at b
  refine ⟨q₀.path.target,q₀.target,d.1,c.labels,c.pure,q₀.sub _ c.critical,q₀.sub _ c.domain,
    ?_,?_,q₀.target _ b _ c.width,q₀.span d⟩
  · rw [q₀.diagonalAgree d c.domain]
    exact c.cover
  rw [q₀.diagonalAgree d c.critical]
  exact c.jump

include q₀ in
theorem ownedQuotient.fixes (d : fiberConstants V X T S₀.K p i) :
    ∀ x, V.mem x k → V.app i x = x := by
  intro x h
  have c := q₀.bridge.core
  exact (q₀.diagonalAgree d (c.source _ c.critical _ h)).trans (q₀.bridge.fixed _ h)


end IU13B2.Dyadic.InternalTree.Loom
