import B2OwnTruthUpdate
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
theorem ownedQuotient.implication
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y') (y : pairedRelation V n X T U U' R R')
    (d : ownedIndex V A S₀ a D) (c : ownedIndex V A S₀ b C)
    (s : fiberChange V S₀.f a b D C r) (r₀ : V.mem r A)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (m : V.Map g₀ D U) (m' : V.Map g₁ C U)
    (t : fiberTruth V S₀.f a D g₀ Y)
    (l : ∀ x, V.mem x D → V.mem (V.app g₀ x) Y → V.mem (V.app g₁ (V.app r x)) R) :
    fiberTruth V S₀.f b C g₁ R := by
  obtain ⟨B,w,z,f⟩ := q₀.cell nw u v pair d.dom x₀ m d.sub
  obtain ⟨B',w',z',f'⟩ := q₀.cell nw u v y c.dom x₁ m' c.sub
  have rule : relativeTicket V (fun _ s => ∀ x y, V.atPair (s 0) x y →
      V.mem x (s 1) → V.mem y (s 2)) :=
    relativeTicket.eachEdge _ ((relativeTicket.mem _ _ _).imp (relativeTicket.mem _ _ _))
  have e := q₀.inner.read rule (push r (push B (V.env B'))) (by
    rintro (_|_|i); exact r₀; exact w; exact w')
  apply (fiberHit.cell z' f').mpr
  apply e.mp _ _ _ s.2 ((fiberHit.cell z f).mp t)
  change ∀ x y, V.atPair r x y → V.mem x B → V.mem y B'
  intro x y xy xr
  apply (f' _ (pair_domain s.1 xy).2).mpr
  rw [← map_at s.1 xy]
  exact l _ (z _ xr) ((f _ (z _ xr)).mp xr)

include q₀ in
theorem ownedQuotient.forward
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y') (iw : V.mem i n)
    (h : ownedHolds V A S₀ n X T U p Y Y')
    (q : IU13B1.Large.project V n X Y i R) (z : IU13B1.Large.project V n T Y' i R')
    (k' : ownedIndex V A S₀ a D) (l : ownedTuple V n X T U p a D g₀ t₀)
    (b₀ : fiberTruth V S₀.f a D g₀ R) : V.mem t₀ R' := by
  obtain ⟨g,gx,m,e⟩ := q₀.path.alterRow q₀.lists q₀.low q₀.domain q₀.level nw u v pair
    k'.dom l.1 l.2.1 iw q
  obtain ⟨r,x,b⟩ := q₀.coord nw u k'.dom gx m iw
  obtain ⟨w,c,eq⟩ := fiberUpdate l.2.2.1 iw (q₀.value k' x b.1)
  refine (z _).mpr ⟨w,(h _ _ _ _ k' ⟨gx,m,c.2.1,?_⟩).mp ?_,c⟩
  · intro j j₀
    by_cases s' : j = i
    · subst j
      exact ⟨_,x,b,eq.symm⟩
    obtain ⟨t,y,tm,act⟩ := l.2.2.2 _ j₀
    exact ⟨t,y,⟨tm.1,fun _ d => (tm.2 _ d).trans ((e _ d).1.2.2 _ j₀ s')⟩,
      act.trans (c.2.2 _ j₀ s')⟩
  exact (fiberHit.congr (fun _ d => (e _ d).2)).mp b₀

end IU13B2.Dyadic.InternalTree.Loom
