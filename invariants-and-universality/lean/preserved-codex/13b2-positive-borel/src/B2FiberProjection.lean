import B2FiberAmalgam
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
theorem fiberModel.project (i : V.mem a I) (j₀ : V.mem b I) (t : V.mem r A)
    (l : fixedProjection V (V.app f r) a b) : ∃ u, fiberChange V f a b K K u := by
  obtain ⟨R,d⟩ := V.relate K K (push K (V.env r)) (fun s =>
    ∀ y, V.mem y (s 2) → fixedProjection V (s 3) (s 0) y → s 1 = y)
    (by unfold fixedProjection; int16410)
  change V.Rel K K R (fun x z => ∀ y, V.mem y K → fixedProjection V r x y → z = y) at d
  obtain ⟨u,m,s'⟩ := select d (fun x h => by
    by_cases t' : ∃ y, V.mem y K ∧ fixedProjection V r x y
    · obtain ⟨y,w,z⟩ := t'
      exact ⟨_,w,fun _ y' q => z.unique q c₀.pure w y'⟩
    exact ⟨_,h,fun _ w z => (t' ⟨_,w,z⟩).elim⟩)
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∀ y, V.mem y (s 0) → fixedProjection V (s 1) x y → V.atPair (s 2) x y) := by
    apply relativeTicket.inside
    apply relativeTicket.inside
    exact (fixedProjection.ticket _ _ _ _).imp (relativeTicket.atPair _ _ _ _)
  have z := c₀.base
  have v := (innerEmbedding.ofFull z.arrow z.source z.target).read rule
    (push K (push r (V.env u))) (by
      rintro (_|_|l')
      · exact z.small
      · exact t
      exact c₀.lowMap (c₀.allRows i) (c₀.allRows j₀) m)
  refine ⟨_,m,v.mp ?_ _ (z.cover _ i) _ (z.cover _ j₀) l⟩
  change ∀ x, V.mem x K → ∀ y, V.mem y K → fixedProjection V r x y → V.atPair u x y
  intro x w y p' t'
  rw [← s' _ w _ p' t']
  exact (m.2 _ w).2


end IU13B2.Dyadic.InternalTree.Loom
