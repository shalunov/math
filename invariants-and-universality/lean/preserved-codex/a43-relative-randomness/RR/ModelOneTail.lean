import RR.ModelWalkDecay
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

variable {B : N M}
def above (F H : Real M → N M) (a : N M) (x : Real M) :=
  plus (H x) a ≤ F x

theorem aboveR (u : Measured F) (v : Measured H) (a : N M) :
    Region M (above F H a) :=
  fun x => ((v x).add (Num.const a)).le (u x)
theorem aboveL (u : Window k F) (v : Window k H) (a : N M) :
    Local k (above F H a) := by
  intro x y h
  unfold above
  rw [u x y h,v x y h]
  exact id

theorem gap_point (F H : Real M → N M) (a : N M) (x : Real M) :
    plus (plus (times (F x) (H x)) (times (H x) (F x)))
      (times (times a a) (ind (above F H a) x)) ≤
    plus (times (F x) (F x)) (times (H x) (H x)) := by
  by_cases h : above F H a x
  · rw [ind,ite_eq_left h,times_one]
    obtain ⟨j,e⟩ := apart h
    rw [e,add_assoc (H x) a j]
    apply ll (monoR _ (square_mono (leP _ j)))
    simp only [add_times,times_add]
    exact Or.inl (by ac_rfl)
  rw [ind,ite_eq_right h,times_zero,p0]
  exact square_aux _ _

theorem gap_norm (c : Coins m) (u : Measured F) (v : Measured H)
    (l : Window c.width F) (t : Window c.width H) (a : N M) :
    times (times a a) (size (above F H a) c.width) ≤ norm c F H := by
  have p : Region M (above F H a) := aboveR u v a
  have w : Measured (fun x => plus (times (F x) (H x)) (times (H x) (F x))) :=
    fun x => (timesD (u x) (v x)).add (timesD (v x) (u x))
  have q : Measured (fun x => times (times a a) (ind (above F H a) x)) :=
    scaleM _ (indM p)
  apply strip (d:=plus (dot c F H) (dot c H F))
  rw [norm_eq c u v,←ind_mass c p (aboveL l t a),←times_mass c _ (indM p)]
  unfold dot
  rw [←mass_plus c (pairM u v) (pairM v u),←mass_plus c w q,
    ←mass_plus c (pairM u u) (pairM v v)]
  apply mass_mono c
  · exact fun x => (w x).add (q x)
  · exact fun x => (timesD (u x) (u x)).add (timesD (v x) (v x))
  exact gap_point _ _ _

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
