import B2OwnAgreeRestrict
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
theorem ownedQuotient.image (d : fiberConstants V X T S₀.K p i) :
    V.mem x (V.app i A) ↔ ∃ y, V.mem y S₀.L ∧ V.app p y = x := by
  constructor
  · intro h
    obtain ⟨a,D,g,e,y,m,rfl⟩ := q₀.pull (q₀.target _ (d.1.2 _ q₀.domain).1 _ h)
    obtain ⟨f,b,n,w⟩ := q₀.constant e.dom q₀.domain
    rw [← q₀.constantCompare d e n q₀.domain w,q₀.memHit e y b m n] at h
    have req : subsetFormula V (fun _ f g x => ∃ y, V.atPair f x y ∧ V.mem y g) := by
      refine ⟨by int16410,?_⟩
      intro _ _ _
      apply relativeTicket.output
      apply relativeTicket.mem
    obtain ⟨R,r,s,t⟩ := q₀.path.split req _ q₀.low _ q₀.domain q₀.level _ e.dom _ y _ q₀.domain
    have l : ∀ x, V.mem x D → (V.mem x R ↔ V.mem (V.app g x) (V.app f x)) := by
      intro x z
      rw [t _ z,w _ z]
      exact ⟨fun ⟨_,a,u⟩ => (map_at m a).symm ▸ u,fun u => ⟨_,(m.2 _ z).2,u⟩⟩
    have sub : V.sub R S₀.K := fun _ z => e.sub _ (s _ z)
    exact q₀.restrict e ⟨⟨e.label,sub,(fiberHit.cell s l).mp h⟩,
      q₀.bridge.unary.small _ r sub⟩ s y m (fun _ z => by
        have u := (l _ (s _ z)).mp z
        rw [w _ (s _ z)] at u
        exact u)
  rintro ⟨x,t,rfl⟩
  obtain ⟨g,a,D,B,rfl,y,h,l,r,v,m⟩ := q₀.bridge.short.classes.entry t
  obtain ⟨_,c,e⟩ := q₀.bridge.unary.read _ _ l
  rw [← map_at q₀.bridge.core.graph c] at e
  have idx : ownedIndex V A S₀ a D :=
    ⟨⟨h,v,(e _ h).mp r⟩,q₀.bridge.unary.small _ (q₀.bridge.unary.inDomain l).1 v⟩
  obtain ⟨f,b,n,w⟩ := q₀.constant idx.dom q₀.domain
  change V.mem (fiberValue V p g a) (V.app i A)
  rw [← q₀.constantCompare d idx n q₀.domain w,q₀.memHit idx (q₀.sub _ y) b (fixedMapUp q₀.sub m) n]
  exact ⟨_,fun _ z => z,idx.hit,fun _ z =>
    ⟨fun _ => by dsimp only; rw [w _ z]; exact (m.2 _ z).1,fun _ => z⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
