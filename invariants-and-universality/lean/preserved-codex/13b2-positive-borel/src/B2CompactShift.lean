import B2CompactRow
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


def lightShift (V : ZFCModel.{0}) (D e o U p q x : V.obj) :=
  (∀ y, V.mem y U → (lightCell V D e o q e y ↔ y = x)) ∧
  ∀ i, V.mem i o → ∀ j, V.mem j o → j = V.succ i →
    ∀ y, V.mem y U → (lightCell V D e o q j y ↔ lightCell V D e o p i y)

theorem lightShift.ticket (V : ZFCModel.{0}) (D e o U p q x : Nat) :
    relativeTicket V (fun _ s => lightShift V (s D) (s e) (s o) (s U) (s p) (s q) (s x)) := by
  unfold lightShift
  repeat' first | apply lightCell.ticket | apply relativeTicket.both | apply relativeTicket.iff |
    apply relativeTicket.inside | apply relativeTicket.eq | apply relativeTicket.succ | apply relativeTicket.imp

theorem lightShift.code (V : ZFCModel.{0}) (D e o U p q x : Nat) :
    V.D (fun s => lightShift V (s D) (s e) (s o) (s U) (s p) (s q) (s x)) := by
  unfold lightShift lightCell lightStamp
  sets16410

theorem lightRow.prepend (r : lightRow V D V.empty V.omega U p f)
    (m : V.Map f V.omega U) (a : V.Map b V.omega U) (s : sharpAssignmentPush V f b x) :
    lightShift V D V.empty V.omega U p q x ↔ lightRow V D V.empty V.omega U q b := by
  have head (y) : V.atPair b V.empty y ↔ y = x := by
    exact ⟨fun u => (map_at a u).symm.trans (map_at a s.1),fun z => z.symm ▸ s.1⟩
  have tail (i) (k : V.mem i V.omega) (y) : V.atPair b (V.succ i) y ↔ V.atPair f i y := by
    refine ⟨fun u => ?_,s.2 _ _ _ k rfl⟩
    have l := (m.2 _ k).2
    exact ((map_at a (s.2 _ _ _ k rfl l)).symm.trans (map_at a u)) ▸ l
  constructor
  · intro h i k y d
    rcases omega_split k with rfl|⟨i,t,rfl⟩
    · exact (h.1 _ d).trans (head _).symm
    exact (h.2 _ t _ k rfl _ d).trans ((r _ t _ d).trans (tail _ t _).symm)
  intro w
  refine ⟨fun y d => (w _ V.laws.infinity.1.1 _ d).trans (head _),?_⟩
  rintro i k _ b₁ rfl y d
  exact (w _ b₁ _ d).trans ((tail _ k _).trans (r _ k _ d).symm)

end IU13B2.Dyadic.InternalTree.Loom
