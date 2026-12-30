import B2FiberJoint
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

def fiberTruth (V : ZFCModel.{0}) (f a D g Y : V.obj) :=
  fiberHit V f a D (fun x => V.mem (V.app g x) Y)

theorem fiberTruth.cell (m : V.Map g₀ D U) (Y : V.obj) :
    ∃ C, V.sub C D ∧ ∀ x, V.mem x D → (V.mem x C ↔ V.mem (V.app g₀ x) Y) := by
  obtain ⟨C,w⟩ := V.cut D (push g₀ (V.env Y)) (fun s =>
    ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by int16410)
  change ∀ x, V.mem x C ↔ V.mem x D ∧ ∃ y, V.atPair g₀ x y ∧ V.mem y Y at w
  refine ⟨_,fun _ h => ((w _).mp h).1,fun x h => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,_,t,p'⟩
    rwa [map_at m t]
  exact fun z => ⟨h,_,(m.2 _ h).2,z⟩

include c₀ in
theorem fiberModel.negative (i : fiberIndex V I K f a D) (m : V.Map g₀ D U)
    (d : minus V U Y Y') : fiberTruth V f a D g₀ Y' ↔ ¬ fiberTruth V f a D g₀ Y := by
  obtain ⟨C,u,r⟩ := fiberTruth.cell m Y
  obtain ⟨B',v,s'⟩ := fiberTruth.cell m Y'
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.mem x (s 1) ↔ ¬V.mem x (s 2))) :=
    relativeTicket.inside _ ((relativeTicket.mem _ _ _).iff (relativeTicket.mem _ _ _).neg)
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push D (push B' (V.env C))) (by
      rintro (_|_|l)
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset (fun _ h => i.sub _ (v _ h))
      exact c₀.lowSubset (fun _ h => i.sub _ (u _ h)))
  have l : ∀ x, V.mem x D → (V.mem x B' ↔ ¬V.mem x C) := by
    intro x h
    rw [s' _ h,d,and_iff_right (m.2 _ h).1,r _ h]
  exact (fiberHit.cell v s').trans ((e.mp l _ i.hit).trans (not_congr (fiberHit.cell u r).symm))

include c₀ in
theorem fiberModel.meet (i : fiberIndex V I K f a D) (m : V.Map g₀ D U)
    (d : IU13B1.Large.meet V Y Y' L) : fiberTruth V f a D g₀ L ↔
      fiberTruth V f a D g₀ Y ∧ fiberTruth V f a D g₀ Y' := by
  obtain ⟨C,u,r⟩ := fiberTruth.cell m Y
  obtain ⟨B',v,s'⟩ := fiberTruth.cell m Y'
  obtain ⟨L',z,t⟩ := fiberTruth.cell m L
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.mem x (s 1) ↔ V.mem x (s 2) ∧ V.mem x (s 3))) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.iff |
      apply relativeTicket.both | apply relativeTicket.mem
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push D (push L' (push C (V.env B')))) (by
      rintro (_|_|_|l)
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset (fun _ h => i.sub _ (z _ h))
      · exact c₀.lowSubset (fun _ h => i.sub _ (u _ h))
      exact c₀.lowSubset (fun _ h => i.sub _ (v _ h)))
  have l : ∀ x, V.mem x D → (V.mem x L' ↔ V.mem x C ∧ V.mem x B') := by
    intro x h
    rw [t _ h,d,r _ h,s' _ h]
  exact (fiberHit.cell z t).trans ((e.mp l _ i.hit).trans
    (and_congr (fiberHit.cell u r).symm (fiberHit.cell v s').symm))


end IU13B2.Dyadic.InternalTree.Loom
