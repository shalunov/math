import RR.ModelTrackBit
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

def outside (r : Rays M) (w n v : N M) (Y : Real M) :=
  ∃ e, trackBit r w n (lo e) < lo v ∧
    bit (sample v) (trackBit r w n (lo e)) ≠ hi e ∧ bit Y (cp (ev (lo e)) (hi e)) = 1

theorem outside_test (r : Rays M) (s : Computes (Null M) α) (t : Computes (Null M) β)
    (v : Computes (Null M) γ) :
    Test (fun i => outside r (α i) (β i) (γ i)) := by
  apply Test.ex (F:=fun i e Y => trackBit r (α i) (β i) (lo e) < lo (γ i) ∧
    bit (sample (γ i)) (trackBit r (α i) (β i) (lo e)) ≠ hi e ∧
      bit Y (cp (ev (lo e)) (hi e)) = 1)
  let a := trackPC r (s.ap ident.left) (t.ap ident.left) ident.right.left
  exact (test_check (Check.lt a (v.ap ident.left).left)).both
    ((test_check (Check.eq (samplePC (v.ap ident.left) a) ident.right.right).neg).both
      (test_bit ((ident.right.left.add ident.right.left).pair ident.right.right)))

theorem outside_spec (r : Rays M) (w n v : N M) (x : Real M) (g : Real M → Real M) :
    outside r w n v (visible g x) ↔
      ¬ Agree (sample v) (Path.act r.act w n x) (lo v) := by
  constructor
  · rintro ⟨e,l,h,t⟩ u
    rw [visible,graph_pair,ev,(join_spec _ _ _).1] at t
    exact h ((u _ l).trans ((track_read r w n _ x).trans t))
  intro h
  apply Classical.byContradiction
  intro e
  apply h
  intro j l
  obtain ⟨i,rfl⟩ := track_onto r w n j
  rw [track_read]
  apply Classical.byContradiction
  intro f
  apply e
  refine ⟨cp i (bit x i),?_⟩
  rw [lo_cp,hi_cp,visible,graph_pair,ev,(join_spec _ _ _).1]
  exact ⟨l,f,rfl⟩

theorem mulPC (s : Computes (Null M) α) (t : Computes (Null M) β) :
    Computes (Null M) (fun i => times (α i) (β i)) :=
  loop (s:=fun i _ y => plus y (β i)) s (kon _) (ident.right.right.add (t.ap ident.left))

theorem powerPC (s : Computes (Null M) α) :
    Computes (Null M) (fun i => pow (α i)) :=
  loop (s:=fun _ _ y => plus y y) s (kon _) (ident.right.right.add ident.right.right)

theorem countPC (b : N M) (s : Computes (Null M) α) :
    Computes (Null M) (fun i => volume b (α i)) :=
  loop (s:=fun _ _ y => times b y) s (kon _) (mulPC (kon _) ident.right.right)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
