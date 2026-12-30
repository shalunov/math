import B2LocalEventJoint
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


include q₀ in
theorem ownedQuotient.extract {P : V.obj → Prop}
    (h : fiberHit V S₀.f a D P) : ∃ x, V.mem x D ∧ P x := by
  by_contra z
  have e : ∀ x, V.mem x D → (V.mem x V.empty ↔ P x) :=
    fun _ g => iff_of_false (V.laws.empty_spec _) (fun y => z ⟨_,g,y⟩)
  have y := (fiberHit.cell (fun x k => (V.laws.empty_spec x k).elim) e).mp h
  have v : relativeTicket V (fun _ s => ∃ x, V.mem x (s 0) ∧ x = x) :=
    relativeTicket.hit _ (relativeTicket.eq _ _ _)
  have w := q₀.bridge.core.source _ q₀.omega _ V.laws.infinity.1.1
  obtain ⟨_,l,_⟩ := (q₀.inner.read v (V.env V.empty) (fun _ => w)).mpr ⟨_,y,rfl⟩
  exact V.laws.empty_spec _ l

include q₀ in
theorem ownedQuotient.injective (d : fiberConstants V X T S₀.K p i) :
    V.InjOn i X := by
  intro x y u v e
  obtain ⟨g,m,t,z⟩ := d.2 _ u
  obtain ⟨h,n,b,r⟩ := d.2 _ v
  have l := q₀.emptyIndex
  have a := q₀.constantOwned l.dom u m t
  have c := q₀.constantOwned l.dom v n b
  obtain ⟨_,s,k⟩ := q₀.extract ((q₀.eqHit l a c m n).mp ((z.trans e).trans r.symm))
  exact (t _ s).symm.trans (k.trans (b _ s))

end IU13B2.Dyadic.InternalTree.Loom
