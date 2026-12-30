import B2OwnAgreeFork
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
theorem ownedQuotient.pairs (i : ownedIndex V A S₀ a D)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ D X) :
    ∃ g, V.mem g X ∧ V.Map g D X ∧ (∀ y, V.mem y D → V.app g y = V.pair (V.app g₀ y) (V.app g₁ y)) ∧
      fiberValue V p g a = V.pair (fiberValue V p g₀ a) (fiberValue V p g₁ a) := by
  have l : requestFormula V (fun _ f g _ _ t z => ∃ y, V.atPair f t y ∧
      ∃ x, V.atPair g t x ∧ z = V.pair y x) := by
    refine ⟨by int16410,?_⟩
    intro _ _ _ _ _ _
    apply relativeTicket.output
    apply relativeTicket.output
    apply relativeTicket.double
  obtain ⟨g,gx,h,b⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level i.dom l x₀ x₁ x₀ x₁
    (fun _ t => by
      have s := q₀.chart.insert.pairs q₀.path.target q₀.chart.omega _ _ (m.2 _ t).1 (n.2 _ t).1
      exact ⟨_,q₀.path.target _ s _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)),
        _,(m.2 _ t).2,_,(n.2 _ t).2,rfl⟩)
  have eq : ∀ y, V.mem y D → V.app g y = V.pair (V.app g₀ y) (V.app g₁ y) := by
    intro y w
    obtain ⟨y',d,z',e,o⟩ := b _ w
    rwa [map_at m d,map_at n e]
  refine ⟨_,gx,h,eq,V.laws.ext _ _ fun x => ?_⟩
  rw [V.laws.pair_spec]
  constructor
  · intro v
    obtain ⟨_,_,_,j',y,t,rfl⟩ := q₀.pull (q₀.target _ (q₀.value i gx h) _ v)
    exact q₀.fork i j' x₀ x₁ gx y m n h t eq v
  rintro (rfl|rfl)
  · refine (q₀.memHit i x₀ gx m h).mpr ⟨D,fun _ h => h,i.hit,fun x v => iff_of_true v ?_⟩
    dsimp only
    rw [eq x v]
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  refine (q₀.memHit i x₁ gx n h).mpr ⟨D,fun _ h => h,i.hit,fun x v => iff_of_true v ?_⟩
  dsimp only
  rw [eq x v]
  exact (V.laws.pair_spec _ _ _).mpr (.inr rfl)

include q₀ in
theorem ownedQuotient.pairRead (i : ownedIndex V A S₀ a D)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (x₂ : V.mem g₂ X)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (h : V.Map g₂ D X)
    (eq : ∀ x, V.mem x D → V.atPair (V.app g₂ x) (V.app g₀ x) (V.app g₁ x)) :
    V.atPair (fiberValue V p g₂ a) (fiberValue V p g₀ a) (fiberValue V p g₁ a) := by
  obtain ⟨u,ux,l,b,e⟩ := q₀.pairs i x₀ x₀ m m
  obtain ⟨v,vx,r,k,t⟩ := q₀.pairs i x₀ x₁ m n
  obtain ⟨w,wx,d,c,z⟩ := q₀.pairs i ux vx l r
  rw [e,t] at z
  change fiberValue V p w a = V.ordered (fiberValue V p g₀ a) (fiberValue V p g₁ a) at z
  change V.mem (V.ordered (fiberValue V p g₀ a) (fiberValue V p g₁ a)) (fiberValue V p g₂ a)
  rw [← z]
  refine (q₀.memHit i wx x₂ d h).mpr ⟨D,fun _ s' => s',i.hit,fun x y => iff_of_true y ?_⟩
  dsimp only
  rw [c _ y,b _ y,k _ y]
  exact eq _ y


end IU13B2.Dyadic.InternalTree.Loom
