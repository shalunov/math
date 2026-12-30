import B2StrictCopyOmega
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


theorem innerEmbedding.sameIndices (e : innerEmbedding V X Y j) (x : V.mem V.omega X)
    (i : V.obj) (s₁ : V.mem i V.omega) : V.app j i = i := by
  obtain ⟨A,h⟩ := V.cut V.omega (V.env j)
    (fun s => V.atPair (s 1) (s 0) (s 0)) (by sets16410)
  change ∀ k, V.mem k A ↔ V.mem k V.omega ∧ V.atPair j k k at h
  have t : V.inductiveSet A := by
    constructor
    · have g := V.laws.infinity.1.1
      have u := e.tx _ x _ g
      have q : relativeTicket V (fun _ s => ∀ z, V.mem z (s 0) → ¬ z = z) := by
        apply relativeTicket.inside
        apply relativeTicket.neg
        apply relativeTicket.eq
      have v := (e.read q (V.env V.empty) (fun _ => u)).mp
        (fun _ b => (V.laws.empty_spec _ b).elim)
      have y : V.app j V.empty = V.empty :=
        V.laws.ext _ _ (fun _ => ⟨fun b => (v _ b rfl).elim,fun b => (V.laws.empty_spec _ b).elim⟩)
      exact (h _).mpr ⟨g,by have r := (e.map.2 _ u).2; rwa [y] at r⟩
    intro k p
    obtain ⟨kw,a⟩ := (h _).mp p
    have l := V.laws.infinity.1.2 _ kw
    have v := e.tx _ x _ l
    have q : V.app j (V.succ k) = V.succ (V.app j k) :=
      (e.read (relativeTicket.succ V 0 1) (push (V.succ k) (V.env k))
        (by rintro (_|n); exact v; exact e.tx _ x _ kw)).mp rfl
    rw [map_at e.map a] at q
    exact (h _).mpr ⟨l,by have r := (e.map.2 _ v).2; rwa [q] at r⟩
  exact map_at e.map ((h _).mp (V.laws.infinity.2 _ t _ s₁)).2

theorem innerEmbedding.member (e : innerEmbedding V X Y j) (m : V.mem a X) (n : V.mem b X) :
    V.mem (V.app j a) (V.app j b) ↔ V.mem a b :=
  (e.read (relativeTicket.mem V 0 1) (push a (V.env b)) (by rintro (_|i); exact m; exact n)).symm

end IU13B2.Dyadic.InternalTree.Loom
