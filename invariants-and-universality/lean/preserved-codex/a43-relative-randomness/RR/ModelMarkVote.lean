import RR.ModelObserve
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

theorem mark_vote (r : Rays M) (c : Coins m) (R : Op M) (Y : Real M) (v t n i w k : N M) :
    (outside r w n v Y ∧ k ≤ pow (depth c t) ∨ k ≤ score c R Y t (Path.encode w n) i) ↔
     k ≤ markCount r c R Y v t n i w := by
  unfold markCount
  by_cases e : outside r w n v Y
  · have a : observe r R Y v t n i w = universeSet := by
      funext y;exact propext ⟨fun _ => trivial,fun _ => Or.inl e⟩
    rw [a,whole]
    exact ⟨fun g => g.elim And.right
      (fun h => ll h (size_max (bitEventR _ _ _ _ _) _)),fun g => .inl ⟨e,g⟩⟩
  have a : observe r R Y v t n i w = bitEvent R Y t (Path.encode w n) i := by
    funext y;exact propext ⟨fun h => h.resolve_left e,Or.inr⟩
  rw [a]
  exact ⟨fun h => h.resolve_left (fun g => e g.1),Or.inr⟩

theorem mark_test (r : Rays M) (sol : Solves c p q R) (v : Computes (Null M) α)
    (t : Computes (Null M) β) (n : Computes (Null M) γ) (i : Computes (Null M) δ)
    (w : Computes (Null M) ε) (k : Computes (Null M) ι) :
    Test (fun j Y => ι j ≤ markCount r c R Y (α j) (β j) (γ j) (δ j) (ε j)) :=
  (((outside_test r w n v).both (test_check (Check.le k (powerPC (depthPC c t))))).either
    (score_test sol t (encodePC w n) i k)).congr (fun _ _ => mark_vote _ _ _ _ _ _ _ _ _ _)

def successes (r : Rays M) (b : N M) (c : Coins m) (R : Op M) (Y : Real M)
    (v t n i : N M) :=
  totalWords b n (markCount r c R Y v t n i)
def failures (r : Rays M) (b : N M) (c : Coins m) (R : Op M) (Y : Real M)
    (v t n i : N M) :=
  totalWords b n (missCount r c R Y v t n i)
def trials (b : N M) (c : Coins m) (t n : N M) :=
  times (pow (depth c t)) (volume b n)

theorem successes_test (r : Rays M) (b : N M) (sol : Solves c p q R)
    (v : Computes (Null M) α) (t : Computes (Null M) β) (n : Computes (Null M) γ)
    (i : Computes (Null M) δ) (k : Computes (Null M) ι) :
    Test (fun j Y => ι j ≤ successes r b c R Y (α j) (β j) (γ j) (δ j)) :=
  word_vote (L:=fun j Y => markCount r c R Y (α j) (β j) (γ j) (δ j)) b n k
    (fun _ _ => mark_in _ _ _ _ _ _ _ _) (mark_test r sol (v.ap ident.left) (t.ap ident.left)
      (n.ap ident.left) (i.ap ident.left) ident.right.left ident.right.right.succ)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
