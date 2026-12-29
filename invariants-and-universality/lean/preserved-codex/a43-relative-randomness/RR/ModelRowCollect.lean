import RR.ModelRowEstimate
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

theorem collect (r : Rays M) (u : Inside f)
    (t : ∀ w, Box n b w →
      ∃ j, Fits h n (f w) j (rowCount B a₀ m j (Path.act r.act w n x))) :
    ∃ j, times (pow j) (times (pow n) (totalWords b n f)) ≤
      times (pow h) (plus (times (pow n) (walk r b (rowCount B a₀ m j) n x))
        (times (volume b n) (pow j))) := by
  obtain ⟨z,v⟩ := box_card b n
  let R := fun i j => Fits h n (f (val M z i)) j
    (rowCount B a₀ m j (Path.act r.act (val M z i) n x))
  have g : SeqDef M R := by
    intro Γ A I J i j
    let w := (FnV.fixed (fnVal M z)).call i
    exact fitsD h n ((FnV.fixed u).call w) j (rowD _ _ _ j
      (actD r.actD w (Num.const _) (RV.const _)))
  obtain ⟨y,v₀⟩ := Consumer.finite_witness g (volume b n)
    (fun i l => t _ (v.has l))
  obtain ⟨j,a⟩ := finite_bound (look_in y) (volume b n)
  let L := fun w => rowCount B a₀ m j (Path.act r.act w n x)
  have q : Inside L := walk_in r (Scalar.row (rowD _ _ _) _) n x
  have d : Inside (fun w => plus (times (pow n) (L w)) (pow j)) :=
    inside_add (mult_in q _) (inside_const _)
  have p := word_mono (n:=n) (b:=b)
    (mult_in (mult_in u (pow n)) (pow j)) (mult_in d (pow h)) (by
      intro w a₀
      obtain ⟨i,l,rfl⟩ := (v.2 _).mp a₀
      exact fits_larger (v₀ i l) (a i l))
  rw [word_times _ _ _ (mult_in u _),word_times _ _ _ u,word_times _ _ _ d,
    word_add _ _ (mult_in q _) (inside_const _),word_times _ _ _ q,word_const] at p
  exact ⟨j,p⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
