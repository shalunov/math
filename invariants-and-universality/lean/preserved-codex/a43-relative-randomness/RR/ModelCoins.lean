import RR.ModelLeast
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

def lane (i : N M) (y : Real M) := tape (fun j => bit y (cp i j))

theorem laneD : FamilyD M (lane (M:=M)) :=
  fun i y => FnV.tape (bitD y.up (i.up.cp (Num.norm (V.last _))))

theorem lane_bit (i : N M) (y : Real M) (j : N M) :
    bit (lane i y) j = bit y (cp i j) := by
  have t : Inside (fun j => bit y (cp i j)) :=
    graph_exists (bitD (RV.const _) ((Num.const _).cp (Num.norm (V.root M))))
  rw [lane,t.bit_tape,bit_bool]

structure Coins (m : N M) where
  width : N M
  list : N M
  full : Lists (Level width) m (look list)

theorem coins (d : N M) : Nonempty (Coins (pow d)) := by
  obtain ⟨u,r⟩ := level_count d
  let a := tab (pow d) (val M u)
  have e (i) (c : i < pow d) : look a i = val M u i := look_tab (fnVal M u) c
  refine ⟨d,a,fun i j s t h => r.1 i j s t ((e i s).symm.trans (h.trans (e j t))),?_⟩
  intro w
  rw [r.2]
  exact ⟨fun ⟨i,y,v⟩ => ⟨i,y,(e i y).trans v⟩,fun ⟨i,y,v⟩ => ⟨i,y,(e i y).symm.trans v⟩⟩

namespace Coins
variable (c : Coins m)

def draw (y : Real M) := index (look c.list) m (Cyl (lane 0 y) c.width)

theorem drawD {Y : Γ → Real M} (y : RV A Y) : Num A (fun z => c.draw (Y z)) :=
  (FnV.fixed (index_in (look_in c.list) m)).call
    (cylD (laneD (Num.const 0) y) (Num.const _))

theorem get (y : Real M) :
    c.draw y < m ∧ look c.list (c.draw y) = Cyl (lane 0 y) c.width :=
  c.full.recovers ⟨_,rfl⟩

theorem draw_iff (h : j < m) (y : Real M) :
    c.draw y = j ↔ Cyl (lane 0 y) c.width = look c.list j :=
  ⟨fun q => ((c.get y).2.symm.trans (congrArg (IU823FO.look c.list) q)),
    fun e => c.full.1 _ _ (c.get y).1 h ((c.get y).2.trans e)⟩

end Coins

end Lottery

end Listing
end RR.Internal
