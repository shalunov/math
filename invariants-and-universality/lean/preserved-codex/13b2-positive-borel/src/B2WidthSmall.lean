import B2WidthTarget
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


def widthCode (V : ZFCModel.{0}) (D A p : V.obj) :=
  (∀ x, V.mem x A → ∃ z, V.mem z D ∧ V.atPair p x z) ∧
  ∀ x, V.mem x A → ∀ y, V.mem y A → ∀ z, V.mem z D → V.atPair p x z → V.atPair p y z → x = y

theorem widthCode.ticket (V : ZFCModel.{0}) (d a p : Nat) :
    relativeTicket V (fun _ s => widthCode V (s d) (s a) (s p)) := by
  unfold widthCode
  repeat' first | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.atPair | apply relativeTicket.both | apply relativeTicket.imp |
    apply relativeTicket.eq

theorem widthCode.moves (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (d : V.mem D X) (m : V.mem A X) (p₀ : V.mem p X) :
    widthCode V D A p ↔ widthCode V (V.app j D) (V.app j A) (V.app j p) :=
  (innerEmbedding.ofFull e a b).read (widthCode.ticket V 0 1 2)
    (push D (push A (V.env p))) (by rintro (_|_|k); exact d; exact m; exact p₀)

theorem widthCode.cover (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (d : V.mem D X) (m : V.mem A X) (fix : ∀ x, V.mem x (V.app j D) → V.mem x X ∧ V.app j x = x)
    (t : ∃ p, V.mem p Y ∧ widthCode V (V.app j D) (V.app j A) p) :
    ∀ x, V.mem x (V.app j A) → ∃ y, V.mem y X ∧ V.app j y = x := by
  have r := innerEmbedding.ofFull e a b
  have l : relativeTicket V (fun U s => ∃ p, V.mem p U ∧ widthCode V (s 0) (s 1) p) := by
    apply relativeTicket.some
    apply widthCode.ticket
  obtain ⟨p,q,w⟩ := (r.read l (push D (V.env A)) (by rintro (_|k); exact d; exact m)).mpr t
  have u := (widthCode.moves e a b d m q).mp w
  intro x o
  obtain ⟨z,v,y⟩ := u.1 _ o
  obtain ⟨k,h⟩ := fix _ v
  have h₁ : relativeTicket V (fun _ s => ∃ y, V.mem y (s 0) ∧ V.atPair (s 1) y (s 2)) := by
    apply relativeTicket.hit
    apply relativeTicket.atPair
  obtain ⟨y₀,w₀,w₁⟩ := (r.read h₁ (push A (push p (V.env z)))
    (by rintro (_|_|l); exact m; exact q; exact k)).mpr ⟨x,o,show V.atPair (V.app j p) x (V.app j z) by
      rw [h]; exact y⟩
  have hit := e.atPair a b q w₁
  change V.atPair (V.app j p) (V.app j y₀) (V.app j z) at hit
  rw [h] at hit
  exact ⟨_,a _ m _ w₀,u.2 _ ((e.mem_iff (a _ m _ w₀) m).mpr w₀) _ o _ v hit y⟩

end IU13B2.Dyadic.InternalTree.Loom
