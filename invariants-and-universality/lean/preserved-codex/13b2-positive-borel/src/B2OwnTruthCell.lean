import B2LocalEventAtoms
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
theorem ownedQuotient.cell
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y')
    (l : V.mem D A) (e : V.mem g₀ X) (m : V.Map g₀ D U) (s : V.sub D S₀.K) :
    ∃ R, V.mem R A ∧ V.sub R D ∧ ∀ x, V.mem x D → (V.mem x R ↔ V.mem (V.app g₀ x) Y) := by
  obtain ⟨R,r,b,q⟩ := q₀.path.traceRow q₀.lists q₀.low q₀.domain q₀.level nw u v pair l e m
  exact ⟨_,q₀.bridge.unary.small _ r (fun _ t => s _ (b _ t)),b,q⟩

include q₀ in
theorem ownedQuotient.neg
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y')
    (h : ownedHolds V A S₀ n X T U p Y Y')
    (l : minus V U Y R) (r : minus V U' Y' R') :
    ownedHolds V A S₀ n X T U p R R' := by
  have next : pairedRelation V n X T U U' R R' := fun _ z => z.neg _ _ (pair _ z) _ _ l r
  intro a D g t i b
  obtain ⟨B,d,s,q⟩ := q₀.cell nw u v pair i.dom b.1 b.2.1 i.sub
  obtain ⟨C,e,z,f⟩ := q₀.cell nw u v next i.dom b.1 b.2.1 i.sub
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.mem x (s 1) ↔ ¬V.mem x (s 2))) :=
    relativeTicket.inside _ ((relativeTicket.mem _ _ _).iff (relativeTicket.mem _ _ _).neg)
  have y := q₀.inner.read rule (push D (push C (V.env B))) (by
    rintro (_|_|w); exact i.dom; exact e; exact d)
  have w : ∀ x, V.mem x D → (V.mem x C ↔ ¬V.mem x B) := by
    intro x k
    rw [f _ k,l,and_iff_right (b.2.1.2 _ k).1,q _ k]
  rw [r,and_iff_right ((v _).mpr b.2.2.1),← h _ _ _ _ i b]
  exact (fiberHit.cell z f).trans ((y.mp w _ i.hit).trans (not_congr (fiberHit.cell s q).symm))

end IU13B2.Dyadic.InternalTree.Loom
