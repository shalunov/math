import B2LocalEventSupports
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


variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


def cutsTo (V : ZFCModel.{0}) (r D x : V.obj) := ∃ y, V.mem y D ∧ fixedProjection V r x y

theorem cutsTo.ticket (V : ZFCModel.{0}) (r D x : Nat) :
    relativeTicket V (fun _ s => cutsTo V (s r) (s D) (s x)) :=
  relativeTicket.hit _ (fixedProjection.ticket _ _ _ _)

include q₀ in
theorem ownedQuotient.cutBoth (r₀ : V.mem r A) (u₀ : V.mem u A)
    (d : V.mem D A) (v : V.mem C A) :
    ∃ B, V.mem B A ∧ V.sub B S₀.K ∧
      ∀ x, V.mem x S₀.K → (V.mem x B ↔ cutsTo V r D x ∧ cutsTo V u C x) := by
  have p : subsetFormula V (fun _ f g x => (∃ r D, f = V.ordered r D ∧ cutsTo V r D x) ∧
      ∃ u C, g = V.ordered u C ∧ cutsTo V u C x) := by
    refine ⟨by unfold cutsTo fixedProjection; int16410,?_⟩
    intro a b x
    repeat' first | apply cutsTo.ticket | apply relativeTicket.unpair | apply relativeTicket.both
  have c := q₀.chart
  have pair := c.insert.pairs c.trans c.omega
  obtain ⟨B,b,t,e⟩ := q₀.path.split p _ q₀.low _ q₀.domain q₀.level _ q₀.bridge.core.domain _
    (pair _ _ (q₀.sub _ r₀) (q₀.sub _ d)) _ (pair _ _ (q₀.sub _ u₀) (q₀.sub _ v))
  refine ⟨_,q₀.bridge.unary.small _ b t,t,fun _ h => (e _ h).trans ?_⟩
  refine ⟨?_,fun l => ⟨⟨_,_,rfl,l.1⟩,_,_,rfl,l.2⟩⟩
  rintro ⟨⟨_,_,f,m⟩,_,_,g,n⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) f
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) g
  exact ⟨m,n⟩

end IU13B2.Dyadic.InternalTree.Loom
