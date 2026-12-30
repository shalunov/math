import B2CofinalSeed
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

theorem fiberHit.sameCell (m : V.Map g₀ D X) (n : V.Map g₁ D X) :
    ∃ R, V.sub R D ∧ ∀ i, V.mem i D → (V.mem i R ↔ V.app g₀ i = V.app g₁ i) := by
  obtain ⟨R,e⟩ := V.cut D (push g₀ (V.env g₁))
    (fun s => ∃ x, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) x) (by int16410)
  change ∀ i, V.mem i R ↔ V.mem i D ∧ ∃ x, V.atPair g₀ i x ∧ V.atPair g₁ i x at e
  refine ⟨R,fun _ v => ((e _).mp v).1,fun i v => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨_,x,b,c⟩ := (e _).mp h
    exact (map_at m b).trans (map_at n c).symm
  intro h
  exact (e _).mpr ⟨v,_,(m.2 _ v).2,h.symm ▸ (n.2 _ v).2⟩

include c₀ in
theorem fiberModel.fork (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (s' : V.Map g₂ D X)
    (hit : fiberHit V f a D (fun x => V.app g₀ x = V.app g₁ x ∨ V.app g₀ x = V.app g₂ x)) :
    fiberValue V p g₀ a = fiberValue V p g₁ a ∨ fiberValue V p g₀ a = fiberValue V p g₂ a := by
  obtain ⟨C,u,t⟩ := fiberHit.sameCell m n
  obtain ⟨R,v,w⟩ := fiberHit.sameCell m s'
  obtain ⟨Y,y,k,o⟩ := hit
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      V.mem x (s 1) ∨ V.mem x (s 2)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.either | apply relativeTicket.mem
  have z := c₀.base
  have sub' : ∀ r, V.sub r D → V.mem r A := fun _ h => c₀.lowSubset (fun _ b => i.sub _ (h _ b))
  have e := (innerEmbedding.ofFull z.arrow z.source z.target).read rule
    (push Y (push C (V.env R))) (by rintro (_|_|_); exact sub' _ y; exact sub' _ u; exact sub' _ v)
  rw [c₀.eqHit i m n,c₀.eqHit i m s',fiberHit.cell u t,fiberHit.cell v w]
  refine e.mp ?_ _ k
  intro x h
  have d := y _ h
  exact ((o _ d).mp h).imp (t _ d).mpr (w _ d).mpr


end IU13B2.Dyadic.InternalTree.Loom
