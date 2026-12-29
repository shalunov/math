import RR.ModelJointRow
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

theorem joint_weight (B a : Real M) (e : m ≤ w) (v : GoodList w l) :
    jointCost B a m w = weight w l (rowCount B a m w) := by
  let c : Coins (pow w) := ⟨w,l,v⟩
  let R := fun i => slice (sectionAt B a m w (point c i)) w
  have t : SeqDef M R := fun i y => rowSliceD B a m (Num.const w) (pointD c i) y
  have u : Measured (rowCount B a m w) := Scalar.row (rowD _ _ _) w
  have p := pile_card (n:=pow w) t (measured_in c u)
    (fun i _ => size_card (sectionR _ _ _ _ _) _)
  let z := Num.norm (V.root M)
  have q : Inside (fun i => cp (look l (lo i)) (hi i)) :=
    graph_exists (((Num.const _).look z.lo).cp z.hi)
  apply Card.value
  apply p.map q
  · rintro _ _ ⟨i,j,g,_,rfl⟩ ⟨k,r,s,_,rfl⟩ h
    simp only [lo_cp,hi_cp] at h
    obtain ⟨h₁,rfl⟩ := cp_inj h
    rw [v.1 _ _ g s h₁]
  intro t
  constructor
  · rintro ⟨x,y,rfl,g,p⟩
    obtain ⟨i,h⟩ := Grid.digit_get c x
    have a₁ : Agree x (point c (Grid.digit c x)) w :=
      fun j u => (point_eq c x j u).symm
    refine ⟨_,⟨_,_,i,⟨y,rfl,section_move e a₁ ⟨g,p⟩⟩,rfl⟩,?_⟩
    rw [lo_cp,hi_cp]
    exact congrArg (fun a => cp a (Cyl y w)) h
  rintro ⟨_,⟨i,_,h,⟨y,rfl,g,p⟩,rfl⟩,rfl⟩
  rw [lo_cp,hi_cp]
  exact ⟨point c i,y,congrArg (fun a => cp a (Cyl y w)) ((level_iff _ _).mp (v.has h)),g,p⟩

theorem row_larger (B a : Real M) (m : N M) (x : Real M) (v : i ≤ j) :
    times (pow j) (rowCount B a m i x) ≤ times (pow i) (rowCount B a m j x) := by
  obtain ⟨k,rfl⟩ := apart v
  rw [←pow_mul,←Grid.chain,power_left k]
  apply left_mono
  rw [rowCount,←size_scale (sectionR _ _ _ _ _) (sectionL _ _ _ _ _)]
  exact size_mono (sectionR _ _ _ _ _) (sectionR _ _ _ _ _) _
    (fun _ h => ⟨h.1,rect_up (leP _ _) h.2⟩)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
