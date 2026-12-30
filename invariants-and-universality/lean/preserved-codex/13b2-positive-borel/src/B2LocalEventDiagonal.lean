import B2LocalEventChange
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
theorem ownedQuotient.diagonal (i : ownedIndex V A S₀ a D)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ D X)
    (z : V.mem U A)
    (u : ∀ x, V.mem x D → (V.mem x U ↔ V.mem (V.app g₀ x) (V.app g₁ x))) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ a) ↔ V.mem a (V.app S₀.f U) := by
  obtain ⟨R,t,b,d⟩ := q₀.event i i x₀ x₁ m n
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.atPair (s 1) x x ↔ V.mem x (s 2))) :=
    relativeTicket.inside _ ((relativeTicket.atPair _ _ _ _).iff (relativeTicket.mem _ _ _))
  have e := q₀.inner.read rule (push D (push R (V.env U))) (by
    rintro (_|_|l); exact i.dom; exact t; exact z)
  exact b.trans (e.mp (fun x l => (d _ _ l l).trans (u _ l).symm) _ i.hit)

include q₀ in
theorem ownedQuotient.memHit (i : ownedIndex V A S₀ a D)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ D X) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ a) ↔
      fiberHit V S₀.f a D (fun x => V.mem (V.app g₀ x) (V.app g₁ x)) := by
  obtain ⟨R,t,_,d⟩ := q₀.event i i x₀ x₁ m n
  have l : subsetFormula V (fun _ f _ x => V.atPair f x x) :=
    ⟨by int16410,fun _ _ _ => relativeTicket.atPair _ _ _ _⟩
  obtain ⟨B,y,s,h⟩ := q₀.path.split l _ q₀.low _ q₀.domain q₀.level _ i.dom _
    (q₀.sub _ t) _ x₀
  have u x (v : V.mem x D) := (h _ v).trans (d _ _ v v)
  have r := q₀.bridge.unary.small _ y (fun _ v => i.sub _ (s _ v))
  exact (q₀.diagonal i x₀ x₁ m n r u).trans (fiberHit.cell s u).symm

end IU13B2.Dyadic.InternalTree.Loom
