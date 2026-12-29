import RR.ModelSparseStep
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

variable {G : Real M → Prop} {d : N M}

def neighbor (r : Rays M) (b : N M) (F : Real M → N M) :=
  partialSum (fun i => pull r i F) b

theorem neighborD (r : Rays M) (u : Measured F) : Scalar (neighbor r · F) :=
  sumD (X:=fun i => pull r i F) (fun i x => u (r.actD i x))

theorem neighborW (u : Measured F) (v : Window k F)
    (a : ∀ i, i < n → r.Reaches i k m) : Window m (neighbor r n F) := by
  have t (x) : Inside (fun i => pull r i F x) :=
    graph_exists (u (r.actD (Num.norm (V.root M)) (RV.const x)))
  intro x y h
  exact sigma_eq (t x) (t y) (fun i l => act_window v (a i l) (refl _) x y h)

theorem sparse_contraction (c : Coins m) (r : Rays M) (g : Region M G) (v : Local c.width G)
    (f : Measured F) (p : Measured H) (t : ∀ x, G x → F x = 0)
    (e : ∀ x, H x = if G x then 0 else neighbor r (eight (pow d)) F x)
    (w : Window k F) (z : Window c.width H) (b : k ≤ c.width)
    (a : ∀ s, s < eight (pow d) → r.Reaches s k c.width)
    (l : ev (ninth M) ≤ d) (y : Thin (fun x => ¬G x) (ninth M)) :
    times (pow (fourthPower M)) (dot c H H) ≤ times (times (pow d) (pow d)) (dot c F F) := by
  let D := pow d
  let E := fun x => ¬G x
  have u : Region M E := fun x => (g x).neg
  have q : Local c.width E :=
    fun x y a h z => h (v y x (fun _ l => (a _ l).symm) z)
  have sf : Supported E (scale D F) := by
    intro x h
    rw [scale,t _ (not_not.mp h),times_zero]
  have sh : Supported E H := fun x h => by rw [e,ite_eq_left (not_not.mp h)]
  have sw : Window k (scale D F) := fun x y h => congrArg (times D) (w x y h)
  have o := sparse_interaction c r u q (scaleM D f) p sf sh sw z b a l y
  have i : interaction c r (eight D) (scale D F) H = times D (dot c H H) := by
    have j : interaction c r (eight D) (scale D F) H = times D (interaction c r (eight D) F H) := by
      have aa := edge_in c r (scaleM D f) p
      have bb := edge_in c r f p
      unfold interaction
      rw [←sigma_times D bb]
      exact sigma_eq aa (mult_in bb D) (fun _ _ => dot_scale c D (pullM _ _ f) p)
    rw [j]
    apply congrArg (times D)
    have y₁ : Scalar (fun i => pull r i F) := fun i x => f (r.actD i x)
    rw [interaction,←dot_partial c y₁ p]
    apply congrArg (mass c)
    funext x
    change times (neighbor r (eight D) F x) (H x) = times (H x) (H x)
    rw [e]
    split
    · rw [times_zero,times_zero]
    rfl
  rw [i,dot_scaled c D f f] at o
  have t₁ : times (pow (fifthPower M)) (dot c H H) ≤
      plus (times (times D D) (dot c F F)) (dot c H H) := by
    apply strip_power d
    exact ll (Or.inl (by unfold D; ac_rfl)) o
  rw [fifthPower,pow_next,add_times] at t₁
  apply strip (d:=dot c H H)
  rw [comm (dot c H H) (times (times D D) _)]
  exact ll (sum_mono (by rw [power_left]; exact Reading.stretch_ge _ _) (refl _)) t₁

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
