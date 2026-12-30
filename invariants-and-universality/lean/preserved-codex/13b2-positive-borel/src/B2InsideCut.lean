import B2InsideEmbedding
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


abbrev innerCriterion (V : ZFCModel.{0}) := V.obj → V.obj → V.obj → V.obj → V.obj → Prop
variable {P₁ : innerCriterion V}

def innerTicket (V : ZFCModel.{0}) (R : innerCriterion V) :=
  ∀ i j k l m, relativeTicket V (fun _ s => R (s i) (s j) (s k) (s l) (s m))

def innerCut (V : ZFCModel.{0}) (R : innerCriterion V) (a b c d p : V.obj) :=
  V.sub p a ∧ ∀ z, V.mem z a → (V.mem z p ↔ R z a b c d)

def innerRule (V : ZFCModel.{0}) (X : V.obj) (R : innerCriterion V) :=
  ∀ a, V.mem a X → ∀ b, V.mem b X → ∀ c, V.mem c X → ∀ d, V.mem d X →
    ∃ p, V.mem p X ∧ innerCut V R a b c d p

theorem innerCut.ticket (t : innerTicket V P₁) (i j k l m : Nat) :
    relativeTicket V (fun _ s => innerCut V P₁ (s i) (s j) (s k) (s l) (s m)) := by
  unfold innerCut
  repeat' first | apply t | apply relativeTicket.sub | apply relativeTicket.both |
    apply relativeTicket.iff | apply relativeTicket.inside | apply relativeTicket.mem

theorem innerRule.rank (v : levels V η H)
    (u : V.D (fun s => P₁ (s 0) (s 1) (s 2) (s 3) (s 4))) :
    innerRule V (V.app H η) P₁ := by
  intro a w b _ c _ d _
  obtain ⟨p,t⟩ := V.cut a (push a (push b (push c (V.env d)))) _ u
  change ∀ z, V.mem z p ↔ V.mem z a ∧ P₁ z a b c d at t
  have l : V.sub p a := fun _ q => ((t _).mp q).1
  exact ⟨_,rank_subset_mem v w l,l,fun _ q => (t _).trans (and_iff_right q)⟩

theorem innerRule.move (t : innerTicket V P₁) (p : innerRule V X P₁)
    (e : innerEmbedding V X Y j) (w : V.mem x X) : innerRule V Y P₁ := by
  have a : relativeTicket V (fun X _ => innerRule V X P₁) := by
    unfold innerRule
    repeat' first | apply innerCut.ticket t | apply relativeTicket.each | apply relativeTicket.some
  exact (e.read a (V.env x) (fun _ => w)).mp p

theorem innerRule.carry (t : innerTicket V P₁) (p : innerRule V X P₁)
    (e : innerEmbedding V X Y j) (u : V.mem a X) (v : V.mem b X) (w : V.mem c X)
    (z : V.mem d X) (l : innerCut V P₁ a b c d D)
    (m : innerCut V P₁ (V.app j a) (V.app j b) (V.app j c) (V.app j d) E) :
    V.mem D X ∧ E = V.app j D := by
  have unique {a b c d P Q} (r : innerCut V P₁ a b c d P) (s : innerCut V P₁ a b c d Q) :
      P = Q := by
    apply V.laws.ext
    intro t
    exact ⟨fun y => (s.2 _ (r.1 _ y)).mpr ((r.2 _ (r.1 _ y)).mp y),
      fun y => (r.2 _ (s.1 _ y)).mpr ((s.2 _ (s.1 _ y)).mp y)⟩
  obtain ⟨P,h,r⟩ := p _ u _ v _ w _ z
  have q : V.mem D X := unique r l ▸ h
  exact ⟨q,unique m ((e.read (innerCut.ticket t 0 1 2 3 4) (push a (push b (push c (push d (V.env D)))))
    (by rintro (_|_|_|_|i); exact u; exact v; exact w; exact z; exact q)).mp l)⟩

end IU13B2.Dyadic.InternalTree.Loom
