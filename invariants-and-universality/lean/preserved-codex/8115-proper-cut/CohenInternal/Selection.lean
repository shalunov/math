import CohenInternal.First
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}

theorem first_effective (u : Stages y P) :
    ∃ Q, Stages y Q ∧ ∀ n B w, picked Q n B w ↔ chooseFirst P n B w :=
  ⟨winner P,winner_stages u,winner_iff u⟩

theorem reverse_first (u : Stages (Listing.blank M) P)
    (b : Runs e (join V s) B) (r : Runs d (join V s) G)
    (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j w, chooseFirst P (cp n j) B w → InCyl G w →
      ¬ low e d V B G (plus n (S j)) (lo w) := by
  obtain ⟨Q,v,h⟩ := first_effective u
  have g : ∀ n, single (picked Q n) := fun n X w t a c =>
    chooseFirst.single _ _ X w t ((h _ _ _).mp a) ((h _ _ _).mp c)
  obtain ⟨m,a⟩ := reverse_blank v g b r rnd
  exact ⟨m,fun n l j w c => a n l j w ((h _ _ _).mpr c)⟩

/-- The two quantified consequences on the actual hidden-base sample,
using the same P, B, V and G at all levels. -/
theorem failure_pair (u : Stages (Listing.blank M) P)
    (b : Runs e (join V s) B) (r : Runs d (join V s) G)
    (rnd : MartinLof (jump (jump V)) s) (bad : ¬TLe G (join (jump (jump V)) B)) :
    (∀ l, ∃ j, ∀ j' ≥ j, low e d V B G l j') ∧
    (∃ m, ∀ n, m ≤ n → ∀ j w, chooseFirst P (cp n j) B w → InCyl G w →
      ¬ low e d V B G (plus n (S j)) (lo w)) :=
  ⟨failure_low b rnd bad d,reverse_first u b r rnd⟩

end CohenInternal
