import B2FiberSubstitution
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

def fiberHit (V : ZFCModel.{0}) (f a D : V.obj) (L : V.obj → Prop) :=
  ∃ R, V.sub R D ∧ V.mem a (V.app f R) ∧ ∀ x, V.mem x D → (V.mem x R ↔ L x)

theorem fiberHit.cell {L₀ : V.obj → Prop} (s' : V.sub R D)
    (p' : ∀ x, V.mem x D → (V.mem x R ↔ L₀ x)) :
    fiberHit V f a D L₀ ↔ V.mem a (V.app f R) := by
  refine ⟨?_,fun z => ⟨_,s',z,p'⟩⟩
  rintro ⟨S,t,z,u⟩
  have e := V.laws.ext S R fun x =>
    ⟨fun w => (p' _ (t _ w)).mpr ((u _ (t _ w)).mp w),
     fun w => (u _ (s' _ w)).mpr ((p' _ (s' _ w)).mp w)⟩
  rwa [← e]

include c₀ in
theorem fiberModel.identity (i : fiberIndex V I K f a D)
    (l : V.sub C D) (h : V.mem a (V.app f C)) :
    ∃ u, fiberChange V f a a C D u ∧ ∀ x, V.mem x C → V.app u x = x := by
  obtain ⟨R,r⟩ := V.relate C D (V.env D) (fun s => s 1 = s 0) (by int16410)
  change V.Rel C D R (fun x y => y = x) at r
  obtain ⟨g,m,v⟩ := select r (fun _ z => ⟨_,l _ z,rfl⟩)
  have k : fiberIndex V I K f a C := ⟨i.label,fun _ e => i.sub _ (l _ e),h⟩
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) → V.atPair (s 1) x x) :=
    relativeTicket.inside _ (relativeTicket.atPair _ _ _ _)
  have b := c₀.base
  have q := (innerEmbedding.ofFull b.arrow b.source b.target).read rule
    (push C (V.env g)) (by rintro (_|_); exact c₀.lowSubset k.sub; exact c₀.lowMap k i m)
  refine ⟨g,⟨m,q.mp ?_ _ h⟩,v⟩
  change ∀ x, V.mem x C → V.atPair g x x
  intro x w
  have l' := (m.2 _ w).2
  rwa [v _ w] at l'

include c₀ in
theorem fiberModel.restrict (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ C X) (l : V.sub C D) (h : V.mem a (V.app f C))
    (e : ∀ x, V.mem x C → V.app g₁ x = V.app g₀ x) :
    fiberValue V p g₁ a = fiberValue V p g₀ a := by
  obtain ⟨u,b,t⟩ := c₀.identity i l h
  have k : fiberIndex V I K f a C := ⟨i.label,fun _ w => i.sub _ (l _ w),h⟩
  exact c₀.reindex k i b n m (fun x w => by rw [t x w,e x w])


end IU13B2.Dyadic.InternalTree.Loom
