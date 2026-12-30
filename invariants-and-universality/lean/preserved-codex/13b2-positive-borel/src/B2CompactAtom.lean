import B2CompactEnv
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


variable {C EL ER ML MR Fl Fr Bdy o : V.obj}
def lightAtom (V : ZFCModel.{0}) (D e o U EL ER ML MR c p : V.obj) :=
  (∃ i, V.mem i o ∧ ∃ j, V.mem j o ∧ ∃ x, V.mem x U ∧
    V.atPair EL c i ∧ V.atPair ER c j ∧ lightCell V D e o p i x ∧ lightCell V D e o p j x) ∨
  ∃ i, V.mem i o ∧ ∃ j, V.mem j o ∧ ∃ x, V.mem x U ∧ ∃ y, V.mem y U ∧
    V.atPair ML c i ∧ V.atPair MR c j ∧ lightCell V D e o p i x ∧ lightCell V D e o p j y ∧ V.mem x y

theorem lightAtom.ticket (V : ZFCModel.{0}) (D e o U EL ER ML MR c p : Nat) :
    relativeTicket V (fun _ s => lightAtom V (s D) (s e) (s o) (s U) (s EL) (s ER)
      (s ML) (s MR) (s c) (s p)) := by
  unfold lightAtom
  repeat' first | apply lightCell.ticket | apply relativeTicket.hit | apply relativeTicket.either |
    apply relativeTicket.both | apply relativeTicket.atPair | apply relativeTicket.mem

theorem lightRow.atom (r : lightRow V D V.empty V.omega U p f)
    (m : V.Map f V.omega U) :
    lightAtom V D V.empty V.omega U G.EL G.ER G.ML G.MR c p ↔
      sharpAtomic V G.EL G.ER G.ML G.MR G.Mk V.empty c f := by
  rw [← rowAtom.read m]
  unfold lightAtom rowAtom
  refine or_congr ?_ ?_
  · exact exists_congr fun _ => and_congr_right fun i =>
      exists_congr fun _ => and_congr_right fun j =>
      exists_congr fun _ => and_congr_right fun x =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr (r _ i _ x) (r _ j _ x)
  exact exists_congr fun _ => and_congr_right fun i =>
    exists_congr fun _ => and_congr_right fun j =>
    exists_congr fun _ => and_congr_right fun x =>
    exists_congr fun _ => and_congr_right fun y =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (r _ i _ x) (and_congr (r _ j _ y) Iff.rfl)

end IU13B2.Dyadic.InternalTree.Loom
