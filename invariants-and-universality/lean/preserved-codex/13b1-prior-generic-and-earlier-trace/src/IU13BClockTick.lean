import IU13BClockRead

namespace IU13B1.Clock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}


def Reading (M : ZFCModel.{0}) (z₀ p y : M.obj) :=
  ∃ z s, p = M.ordered z s ∧ M.atPair s z₀ y ∧ ∀ w, M.atPair s z₀ w → w = y

theorem exclusive (l : Reading M z₀ p x) (r' : Reading M z₀ p y) : x = y := by
  obtain ⟨_,_,rfl,i',_⟩ := l
  obtain ⟨_,_,eq,_,k'⟩ := r'
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact k' _ i'

theorem reports (st : State M i x e u v p s) (m' : M.Map s i X) (a' : M.atPair s M.empty y) :
    Reading M M.empty p y := by
  obtain ⟨z,_,eq⟩ := st
  exact ⟨_,_,eq,a',fun _ h' => (map_at m' h').symm.trans (map_at m' a')⟩

def Tick (M : ZFCModel.{0}) (z₀ κ H p q : M.obj) :=
  ∃ y, M.mem y κ ∧ Reading M z₀ q y ∧
    (¬M.mem q H → ∀ t, Reading M z₀ p t → M.mem y t)

def Connect (M : ZFCModel.{0}) (o p q x i : M.obj) :=
  M.mem i o ∧ ∃ j e u v s t, j = M.succ i ∧
    State M i x e u v p s ∧ State M j x e u v q t

theorem tick_def (M : ZFCModel.{0}) (z₀ κ H p q : Nat) :
    M.D (fun s => Tick M (s z₀) (s κ) (s H) (s p) (s q)) := by
  unfold Tick Reading
  int16410

theorem connect_def (M : ZFCModel.{0}) (o p q x i : Nat) :
    M.D (fun s => Connect M (s o) (s p) (s q) (s x) (s i)) := by
  unfold Connect State View Wadge.part
  sets16410

end IU13B1.Clock
