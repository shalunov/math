import B2OwnTruthCell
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
theorem ownedQuotient.conj
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y')
    (pair' : pairedRelation V n X T U U' B C)
    (h : ownedHolds V A S₀ n X T U p Y Y') (h' : ownedHolds V A S₀ n X T U p B C)
    (l : IU13B1.Large.meet V Y B R) (r : IU13B1.Large.meet V Y' C R') :
    ownedHolds V A S₀ n X T U p R R' := by
  have next : pairedRelation V n X T U U' R R' := fun _ z =>
    z.conj _ _ _ _ (pair _ z) (pair' _ z) _ _ l r
  intro a D g t i b
  obtain ⟨P,d,s,q⟩ := q₀.cell nw u v pair i.dom b.1 b.2.1 i.sub
  obtain ⟨Q,d',s',q'⟩ := q₀.cell nw u v pair' i.dom b.1 b.2.1 i.sub
  obtain ⟨F,e,z,f⟩ := q₀.cell nw u v next i.dom b.1 b.2.1 i.sub
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.mem x (s 1) ↔ V.mem x (s 2) ∧ V.mem x (s 3))) :=
    relativeTicket.inside _ ((relativeTicket.mem _ _ _).iff ((relativeTicket.mem _ _ _).both
      (relativeTicket.mem _ _ _)))
  have y := q₀.inner.read rule (push D (push F (push P (V.env Q)))) (by
    rintro (_|_|_|w); exact i.dom; exact e; exact d; exact d')
  have w : ∀ x, V.mem x D → (V.mem x F ↔ V.mem x P ∧ V.mem x Q) := by
    intro x k
    rw [f _ k,l,q _ k,q' _ k]
  rw [r,← h _ _ _ _ i b,← h' _ _ _ _ i b]
  exact (fiberHit.cell z f).trans ((y.mp w _ i.hit).trans
    (and_congr (fiberHit.cell s q).symm (fiberHit.cell s' q').symm))

include q₀ in
theorem ownedQuotient.coord (nw : V.mem n V.omega) (u : codes V n X U)
    (d : V.mem D A) (x : V.mem g₀ X) (m : V.Map g₀ D U) (iw : V.mem i n) :
    ∃ h, V.mem h X ∧ fiberRow V X D g₀ i h := by
  have f : requestFormula V (fun _ f a _ _ k y => ∃ l, V.atPair f k l ∧ V.atPair l a y) :=
    ⟨by int16410,fun _ _ _ _ _ _ => relativeTicket.output _ _ (relativeTicket.atPair _ _ _ _)⟩
  have l := q₀.path.target _ (q₀.path.target _ q₀.chart.omega _ nw) _ iw
  obtain ⟨r,b,h,t⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level d f x l x x
    (fun k e => by
      have a := (m.2 _ e).1
      have v := ((u _).mp a).2 _ iw
      exact ⟨_,v.1,_,(m.2 _ e).2,v.2⟩)
  refine ⟨_,b,h,?_⟩
  intro k v
  obtain ⟨_,s,p⟩ := t _ v
  rw [map_at m s]
  exact (map_at ((u _).mp (pair_domain m s).2) p).symm

end IU13B2.Dyadic.InternalTree.Loom
