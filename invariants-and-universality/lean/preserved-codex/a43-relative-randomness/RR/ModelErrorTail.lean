import RR.ModelMomentStep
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

def excessive (F : Real M → N M) (d n : N M) (x : Real M) :=
  pow (times n d) ≤ stretch (F x) n

theorem excessiveR (u : Measured F) (d n : N M) : Region M (excessive F d n) :=
  fun x => (Num.const _).le (stretchD (u x) (Num.const _))

theorem excessiveL (v : Window k F) (d n : N M) : Local k (excessive F d n) := by
  intro x y h
  unfold excessive
  rw [v x y h]
  exact id

theorem square_mono {a b : N M} (h : a ≤ b) : times a a ≤ times b b :=
  ll (Grid.scaled_mono h _) (left_mono _ h)

theorem squared_shift (a n : N M) :
    times (stretch a n) (stretch a n) = stretch (times a a) (ev n) := by
  rw [←power_left,←power_left,ev,←pow_mul]
  ac_rfl

theorem exceed_point (F : Real M → N M) (d n : N M) (x : Real M) :
    times (pow (times n (ev d))) (ind (excessive F d n) x) ≤
    times (pow (ev n)) (times (F x) (F x)) := by
  by_cases h : excessive F d n x
  · rw [ind,ite_eq_left h,times_one,power_left,←squared_shift,ev,times_add,←pow_mul]
    exact square_mono h
  rw [ind,ite_eq_right h,times_zero]
  exact zle _

theorem count_bound (c : Coins m) (u : Measured F) (v : Window c.width F) (d n : N M) :
    stretch (size (excessive F d n) c.width) (times n (ev d)) ≤
    stretch (dot c F F) (ev n) := by
  let a := pow (times n (ev d))
  let b := pow (ev n)
  have i : Region M (excessive F d n) := excessiveR u d n
  have y : Measured (fun x => times (F x) (F x)) := pairM u u
  rw [←power_left,←power_left,←ind_mass c i (excessiveL v _ _),dot,
    ←times_mass c _ (indM i),←times_mass c (H:=fun x => times (F x) (F x)) _ y]
  exact mass_mono c (F:=scale a (ind (excessive F d n))) (H:=scale b (fun x => times (F x) (F x)))
    (scaleM a (indM i)) (scaleM b (F:=fun x => times (F x) (F x)) y) (exceed_point _ _ _)

theorem four_n (n : N M) : times n (fourthPower M) = plus (ev n) (ev n) := by
  change times n (S (S (S (S 0)))) = _
  rw [times_comm]
  simp only [timesS,times0,zp,ev]
  ac_rfl

theorem tail_price (u : Measured F) {d : N M} (h : Budget F d n) :
    Thin (excessive F d n) (ev n) := by
  obtain ⟨t,v,g⟩ := h
  obtain ⟨c,e⟩ := coins_at t
  have w : Window c.width F := by rw [e];exact v
  apply Reading.clopen_thin (excessiveR u _ _) (excessiveL w _ _)
  have p : stretch (dot c F F) (times n (fourthPower M)) ≤ stretch (pow t) (times n (ev d)) :=
    g t c.list (refl _) (by simpa only [GoodList,e] using c.full)
  rw [four_n,stretch_assoc] at p
  have o := ll p (Or.inl (congrArg (fun a => stretch (pow a) (times n (ev d))) e.symm))
  apply cancel_stretch (n:=times n (ev d))
  rw [stretch_swap]
  exact ll (stretch_mono _ (count_bound c u w d n)) o

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
