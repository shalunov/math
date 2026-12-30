import B2LocalEventClasses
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
theorem ownedQuotient.constant (e : V.mem D A) (y : V.mem x X) :
    ∃ g, V.mem g X ∧ V.Map g D X ∧ ∀ a, V.mem a D → V.app g a = x := by
  have r : requestFormula V (fun _ f _ _ _ _ z => z = f) :=
    ⟨by int16410,fun _ _ _ _ _ _ => relativeTicket.eq _ _ _⟩
  exact q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level e r y y y y
    (fun _ _ => ⟨_,y,rfl⟩)

include q₀ in
theorem ownedQuotient.constantOwned (e : V.mem D A) (y : V.mem x X)
    (m : V.Map f D X) (c : ∀ a, V.mem a D → V.app f a = x) : V.mem f X := by
  obtain ⟨g,z,t,b⟩ := q₀.constant e y
  rwa [V.map_ext m t (fun _ l => (c _ l).trans (b _ l).symm)]

include q₀ in
theorem ownedQuotient.constants : ∃ g, fiberConstants V X T S₀.K p g := by
  obtain ⟨R,r⟩ := V.relate X T (push S₀.K (push X (push V.empty (V.env p)))) (fun s =>
    ∃ g, V.Map g (s 2) (s 3) ∧ (∀ i, V.mem i (s 2) → V.atPair g i (s 0)) ∧
      ∃ w, w = V.ordered g (s 4) ∧ V.atPair (s 5) w (s 1)) (by sets16410)
  change V.Rel X T R (fun x y => ∃ g, V.Map g S₀.K X ∧
    (∀ i, V.mem i S₀.K → V.atPair g i x) ∧ ∃ w, w = V.ordered g V.empty ∧ V.atPair p w y) at r
  obtain ⟨g,m,c⟩ := select r (fun x a => by
    obtain ⟨f,f₀,f₁,f₂⟩ := q₀.constant q₀.bridge.core.domain a
    have l := q₀.map.2 _ (q₀.rep q₀.emptyIndex f₀ f₁)
    exact ⟨_,l.1,f,f₁,fun i z => by rw [← f₂ _ z]; exact (f₁.2 _ z).2,_,rfl,l.2⟩)
  refine ⟨_,m,?_⟩
  intro x a
  obtain ⟨f,d,e,_,rfl,k'⟩ := c _ a
  exact ⟨_,d,fun _ w => map_at d (e _ w),map_at q₀.map k'⟩

include q₀ in
theorem ownedQuotient.quotient (d : fiberConstants V X T S₀.K p i) :
    subtreeQuotient V X T i S₀.I S₀.K S₀.E S₀.F L p := by
  refine ⟨q₀.reps,q₀.map,q₀.onto,q₀.mem,?_⟩
  intro x y b
  have a := (pair_domain d.1 b).1
  obtain ⟨g,m,z,u⟩ := d.2 _ a
  have l := q₀.emptyIndex
  have r := q₀.constantOwned l.dom a m z
  refine ⟨_,l.label,_,r,m,?_,_,?_,rfl⟩
  · intro i iw
    rw [← z _ iw]
    exact (m.2 _ iw).2
  rw [← map_at d.1 b,← u]
  exact (q₀.map.2 _ (q₀.rep l r m)).2

end IU13B2.Dyadic.InternalTree.Loom
