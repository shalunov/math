import B2FiberDecision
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.implication (i : fiberIndex V I K f a D)
    (k : fiberIndex V I K f b C) (u₀ : fiberChange V f a b D C u)
    (n : V.Map g₁ C U)
    (t : fiberTruth V f a D g₀ Y)
    (l : ∀ x, V.mem x D → V.mem (V.app g₀ x) Y → V.mem (V.app g₁ (V.app u x)) Y') :
    fiberTruth V f b C g₁ Y' := by
  obtain ⟨R,s',w,t'⟩ := t
  obtain ⟨B',v,r⟩ := fiberTruth.cell n Y'
  have rule : relativeTicket V (fun _ s => ∀ x y, V.atPair (s 0) x y →
      V.mem x (s 1) → V.mem y (s 2)) := by
    apply relativeTicket.eachEdge
    exact (relativeTicket.mem _ _ _).imp (relativeTicket.mem _ _ _)
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push u (push R (V.env B'))) (by
      rintro (_|_|l')
      · exact c₀.lowMap i k u₀.1
      · exact c₀.lowSubset (fun _ h => i.sub _ (s' _ h))
      exact c₀.lowSubset (fun _ h => k.sub _ (v _ h)))
  apply (fiberHit.cell v r).mpr
  apply e.mp _ _ _ u₀.2 w
  change ∀ x y, V.atPair u x y → V.mem x R → V.mem y B'
  intro x y xy xr
  apply (r _ (pair_domain u₀.1 xy).2).mpr
  rw [← map_at u₀.1 xy]
  exact l _ (s' _ xr) ((t' _ (s' _ xr)).mp xr)

theorem fiberUpdate (m : V.Map g₀ n X) (u : V.mem i n) (x₀ : V.mem x X) :
    ∃ g, column V n X g₀ g i ∧ V.app g i = x := by
  obtain ⟨R,r⟩ := V.relate n X (push i (push x (V.env g₀))) (fun s =>
    (s 0 = s 2 → s 1 = s 3) ∧ (s 0 ≠ s 2 → V.atPair (s 4) (s 0) (s 1))) (by int16410)
  change V.Rel n X R (fun j y => (j = i → y = x) ∧ (j ≠ i → V.atPair g₀ j y)) at r
  obtain ⟨g,t,a⟩ := select r (fun j b => by
    by_cases l : j = i
    · exact ⟨_,x₀,fun _ => rfl,fun e => (e l).elim⟩
    exact ⟨_,(m.2 _ b).1,fun e => (l e).elim,fun _ => (m.2 _ b).2⟩)
  exact ⟨_,⟨m,t,fun _ h e => map_at m ((a _ h).2 e)⟩,(a _ u).1 rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
