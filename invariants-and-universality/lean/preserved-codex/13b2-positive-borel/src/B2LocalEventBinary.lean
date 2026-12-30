import B2LocalEventQuotient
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
theorem ownedQuotient.event (i : ownedIndex V A S₀ a D) (j₀ : ownedIndex V A S₀ b C)
    (x : V.mem g₀ X) (y : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ C X) :
    ∃ R, V.mem R A ∧
      (V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.atPair (V.app S₀.f R) a b) ∧
      ∀ s t, V.mem s D → V.mem t C → (V.atPair R s t ↔ V.mem (V.app g₀ s) (V.app g₁ t)) := by
  have p₀ : subsetFormula V (fun _ f g z =>
      ∃ i k, z = V.ordered i k ∧ ∃ u, V.atPair f i u ∧ ∃ v, V.atPair g k v ∧ V.mem u v) := by
    refine ⟨by int16410,?_⟩
    intro a b c
    repeat' first | apply relativeTicket.unpair | apply relativeTicket.output |
      apply relativeTicket.mem
  obtain ⟨R,r,z,e⟩ := q₀.path.split p₀ _ q₀.low _ q₀.domain q₀.level _
    q₀.bridge.binary.input _ x _ y
  have t : ShortBinaryTest V g₀ g₁ R false := by
    intro w
    constructor
    · intro h
      obtain ⟨l,u,v,_,d,_,s,k⟩ := (e _ (z _ h)).mp h
      exact ⟨l,u,_,_,d,s,v,k⟩
    rintro ⟨l,u,_,_,d,s,rfl,k⟩
    have l' := (product_entry q₀.bridge.powers _ _).mpr
      ⟨i.sub _ (pair_domain m d).1,j₀.sub _ (pair_domain n s).1⟩
    exact (e _ l').mpr ⟨_,_,rfl,_,d,_,s,k⟩
  refine ⟨_,q₀.bridge.binary.small _ r z,q₀.binary i j₀ x y m n z r t,?_⟩
  intro u v l k
  refine (t _).trans ⟨?_,fun h => ⟨_,_,_,_,(m.2 _ l).2,(n.2 _ k).2,rfl,h⟩⟩
  rintro ⟨_,_,_,_,x',y',d,h⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) d
  rw [map_at m x',map_at n y']
  exact h

end IU13B2.Dyadic.InternalTree.Loom
