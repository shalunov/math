import RR.ModelSectionTail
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

variable {T Z₀ : Real M → Prop} {q : N M}

def Fits (h n s j u : N M) :=
  times (pow j) (times (pow n) s) ≤
    times (pow h) (plus (times (pow n) u) (pow j))

theorem fitsD {A₀ : Γ → N M} (h n : N M) (s : Num A I) (j : Num A K) (u : Num A A₀) :
    D A (fun t => Fits h n (I t) (K t) (A₀ t)) :=
  (timesD (powD j) (timesD (Num.const _) s)).le
    (timesD (Num.const _) ((timesD (Num.const _) u).add (powD j)))

theorem fits_level (y : Region M T) (z : Local h T) (u : h ≤ j) (l : n < b)
    (t : Debit j (size T j) q b (S 1)) : Fits h n (size T h) j q := by
  obtain ⟨r,g⟩ := apart (Sle.mpr l)
  rw [g] at t
  have e : Debit j (size T j) q n 1 := by
    apply down_one
    rw [plus_one]
    exact Debit.less (l:=r) (t.weaken (stretch_ge _ _))
  obtain ⟨i,rfl⟩ := apart u
  unfold Debit at e
  rw [size_scale y z,←power_left,←power_left,←power_left] at e
  apply ll _ (left_mono (pow h) e)
  rw [←pow_mul]
  exact Or.inl (by ac_rfl)

theorem fits_larger (e : Fits h n s i (rowCount B a₀ m i x)) (l : i ≤ j) :
    Fits h n s j (rowCount B a₀ m j x) := by
  have t := row_larger B a₀ m x l
  unfold Fits
  apply strip_power i
  refine ll (Or.inl (by ac_rfl)) (ll (left_mono (pow j) e) ?_)
  rw [times_add (pow h),times_add (pow h),times_add (pow j),times_add (pow i)]
  apply sum_mono _ (Or.inl (by ac_rfl))
  refine ll (Or.inl (by ac_rfl))
    (ll (left_mono (times (pow h) (pow n)) t) (Or.inl (by ac_rfl)))

theorem row_estimate (u : Region M T) (v : Local h T)
    (p : Price T Z₀ b 1) (l : n < b)
    (e : ∀ y, Z₀ y → ∃ i, sectionAt B a₀ m i x y) :
    ∃ j, Fits h n (size T h) j (rowCount B a₀ m j x) := by
  obtain ⟨j,t,s⟩ := section_debit u v p e
  exact ⟨j,fits_level u v s l t⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
