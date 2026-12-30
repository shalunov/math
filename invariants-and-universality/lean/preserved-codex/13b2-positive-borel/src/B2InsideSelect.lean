import B2FixedTreePairFix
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


def innerSat (V : ZFCModel.{0}) (X : V.obj) (φ : Formula) (y z : V.obj) :=
  sharpClassSat V.mem (fun b => V.mem b X) (push y (V.env z)) φ

theorem innerSat.ticket (V : ZFCModel.{0}) (φ : Formula) (i j : Nat) :
    relativeTicket V (fun X s => innerSat V X φ (s i) (s j)) := by
  refine ⟨sharpRename (push i (fun _ => j)) φ,fun X _ s _ => ?_⟩
  rw [sharp_class_rename]
  have e : s ∘ push i (fun _ => j) = push (s i) (V.env (s j)) := by
    funext k
    cases k <;> rfl
  rw [e]; rfl

theorem innerSat.definable (V : ZFCModel.{0}) (φ : Formula) (k i j : Nat) :
    V.D (fun s => innerSat V (s k) φ (s i) (s j)) := by
  refine ⟨sharpRelativize (.mem 0 1) k (sharpRename (push i (fun _ => j)) φ),fun s => ?_⟩
  rw [sharp_relativize,sharp_class_rename]
  have e : s ∘ push i (fun _ => j) = push (s i) (V.env (s j)) := by
    funext m
    cases m <;> rfl
  rw [e]; rfl

def innerChosen (V : ZFCModel.{0}) (X : V.obj) (φ : Formula) (f p : V.obj) :=
  ∀ t y, V.atPair p t y → ∀ z, V.mem z X →
    (∃ x, V.atPair f t x ∧ innerSat V X φ z x) → ∃ u, V.atPair f t u ∧ innerSat V X φ y u

def innerSelect (V : ZFCModel.{0}) (X : V.obj) (φ : Formula) :=
  ∀ K, V.mem K X → ∀ f, V.mem f X → ∃ D, V.mem D X ∧ ∃ p, V.mem p X ∧
    V.Map p K D ∧ innerChosen V X φ f p

theorem innerChosen.ticket (V : ZFCModel.{0}) (φ : Formula) (i j : Nat) :
    relativeTicket V (fun X s => innerChosen V X φ (s i) (s j)) := by
  unfold innerChosen
  repeat' first | apply innerSat.ticket | apply relativeTicket.eachEdge | apply relativeTicket.output |
    apply relativeTicket.each | apply relativeTicket.imp

end IU13B2.Dyadic.InternalTree.Loom
