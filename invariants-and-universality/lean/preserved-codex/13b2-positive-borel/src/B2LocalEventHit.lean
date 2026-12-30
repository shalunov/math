import B2LocalEventEquality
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
theorem ownedQuotient.equality (i : ownedIndex V A S₀ a D)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ D X) :
    ∃ R, V.mem R A ∧ V.sub R D ∧ ∀ t, V.mem t D → (V.mem t R ↔ V.app g₀ t = V.app g₁ t) := by
  have l : subsetFormula V (fun _ f g t => ∃ y, V.atPair f t y ∧ V.atPair g t y) :=
    ⟨by int16410,fun _ _ _ => relativeTicket.output _ _ (relativeTicket.atPair _ _ _ _)⟩
  obtain ⟨R,r,d,e⟩ := q₀.path.split l _ q₀.low _ q₀.domain q₀.level _ i.dom _ x₀ _ x₁
  refine ⟨_,q₀.bridge.unary.small _ r (fun _ t => i.sub _ (d _ t)),d,fun t v => (e _ v).trans ?_⟩
  constructor
  · rintro ⟨_,f,g⟩
    exact (map_at m f).trans (map_at n g).symm
  exact fun k => ⟨_,(m.2 _ v).2,by rw [k]; exact (n.2 _ v).2⟩

include q₀ in
theorem ownedQuotient.eqHit (i : ownedIndex V A S₀ a D)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ D X) :
    fiberValue V p g₀ a = fiberValue V p g₁ a ↔
      fiberHit V S₀.f a D (fun x => V.app g₀ x = V.app g₁ x) := by
  constructor
  · intro h
    obtain ⟨g,x,t,b⟩ := q₀.singleton i x₁ n
    have u : V.mem (fiberValue V p g₁ a) (fiberValue V p g a) := by
      apply (q₀.memHit i x₁ x n t).mpr
      refine ⟨D,fun _ w => w,i.hit,fun y l => ?_⟩
      dsimp only; rw [b _ l,V.laws.pair_spec]
      exact ⟨fun _ => .inl rfl,fun _ => l⟩
    rw [← h] at u
    obtain ⟨R,r,y,d⟩ := (q₀.memHit i x₀ x m t).mp u
    refine ⟨_,r,y,fun z l => (d _ l).trans ?_⟩
    dsimp only; rw [b _ l,V.laws.pair_spec]
    exact ⟨fun a => a.elim id id,Or.inl⟩
  intro h
  obtain ⟨R,r,y,d⟩ := q₀.equality i x₀ x₁ m n
  exact q₀.eqSet i x₀ x₁ m n r y ((fiberHit.cell y d).mp h) (fun _ a => (d _ (y _ a)).mp a)

end IU13B2.Dyadic.InternalTree.Loom
