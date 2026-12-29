import RR.ModelLowCap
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

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

variable {E A₀ : Real M} {o : N M}

theorem shift_slack {x y : N M}
    (h : plus (times (pow (widthOf v i k)) y) x ≤ times (pow k) x)
    (u : k ≤ s) :
    ∃ C, pow s = plus C (pow (cut s k)) ∧
      times (pow (widthOf v i s)) y ≤ times C x := by
  obtain ⟨l,rfl⟩ := apart u
  obtain ⟨C,e⟩ := apart (Radius.pow_mono (leQ k l))
  refine ⟨C,by rw [cut_plus,comm C];exact e,?_⟩
  apply strip (d:=times (pow l) x)
  rw [←add_times,←e]
  have t := left_mono (pow l) h
  rw [times_add,Grid.chain,Grid.chain (pow l) (pow k),pow_mul,pow_mul] at t
  rw [comm l k,comm l (widthOf v i k)] at t
  rw [comm (times (pow l) x),widthOf,←add_assoc]
  exact t

theorem high_cap (u : High J i (sample v) (lo v)) :
    ∃ B k, EnclosesFalse J i B ∧ ∀ s, k ≤ s → ∃ C,
      pow s = plus C (pow (cut s k)) ∧ JointCap B (sample v) (lo v) (widthOf v i s) C := by
  obtain ⟨B,k,e,h⟩ := u
  refine ⟨B,k,e,fun s a => ?_⟩
  have f (j) (l : lo v ≤ j) := shift_slack (v:=v) (i:=i)
    ((normalize_slack _ l _ _ _).mp (h j l)) a
  obtain ⟨C,p,_⟩ := f (lo v) (refl _)
  refine ⟨C,p,fun j l => ?_⟩
  obtain ⟨D,r,t⟩ := f j l
  rw [comm C] at p
  rw [comm D] at r
  have q := cancel (p.symm.trans r)
  rw [q,pow_mul]
  exact t

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
