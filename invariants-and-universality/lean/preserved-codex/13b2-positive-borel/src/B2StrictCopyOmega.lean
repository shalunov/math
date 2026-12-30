import B2RegularFoldActual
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


def internalInductive (V : ZFCModel.{0}) (a : V.obj) :=
  (∃ x, V.mem x a ∧ ∀ z, V.mem z x → ¬ z = z) ∧
    ∀ k, V.mem k a → ∃ m, V.mem m a ∧ m = V.succ k

theorem internalInductive.iff : internalInductive V a ↔ V.inductiveSet a := by
  constructor
  · rintro ⟨⟨x,z,y⟩,p⟩
    have e : x = V.empty := V.laws.ext _ _ (fun i =>
      ⟨fun b => (y _ b rfl).elim,fun b => (V.laws.empty_spec _ b).elim⟩)
    subst x
    exact ⟨z,fun i b => by obtain ⟨_,q,rfl⟩ := p _ b; exact q⟩
  exact fun b => ⟨⟨_,b.1,fun _ p => (V.laws.empty_spec _ p).elim⟩, fun _ p => ⟨_,b.2 _ p,rfl⟩⟩

theorem internalInductive.ticket (V : ZFCModel.{0}) (i : Nat) :
    relativeTicket V (fun _ s => internalInductive V (s i)) := by
  unfold internalInductive
  repeat' first | apply relativeTicket.hit | apply relativeTicket.inside | apply relativeTicket.both |
    apply relativeTicket.neg | apply relativeTicket.eq | apply relativeTicket.succ

theorem innerEmbedding.sameOmega (e : innerEmbedding V X Y j)
    (x : V.mem V.omega X) (y : V.mem V.omega Y) : V.app j V.omega = V.omega := by
  have t : relativeTicket V (fun X s => internalInductive V (s 0) ∧
      ∀ a, V.mem a X → internalInductive V a → V.sub (s 0) a) := by
    repeat' first | apply internalInductive.ticket | apply relativeTicket.both |
      apply relativeTicket.each | apply relativeTicket.imp | apply relativeTicket.sub
  obtain ⟨u,h⟩ := (e.read t (V.env V.omega) (fun _ => x)).mp
    ⟨internalInductive.iff.mpr V.laws.infinity.1,
      fun _ _ d => V.laws.infinity.2 _ (internalInductive.iff.mp d)⟩
  exact V.laws.ext _ _ (fun i =>
    ⟨h _ y (internalInductive.iff.mpr V.laws.infinity.1) i,V.laws.infinity.2 _ (internalInductive.iff.mp u) i⟩)

end IU13B2.Dyadic.InternalTree.Loom
