import NilHost1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

theorem host_symm (c : Comm V E) (F x y : V.obj) : host V E F x y = host V E F y x := by
  have flip {x y} (p : Keep V E F x y) : Keep V E F y x :=
    ⟨p.2.1,p.1,p.2.2.1,fun s => (p.2.2.2.1 s).symm,fun h => (p.2.2.2.2 h).symm⟩
  unfold host
  by_cases h : Keep V E F x y
  · rw [ite_eq_left h,ite_eq_left (flip h),h.2.2.2.2 c]
  rw [ite_eq_right h,ite_eq_right (fun w => h (flip w))]

def Presents (V : ZFCModel.{0}) (E F M : V.obj) :=
  ∀ ⦃x y⦄, V.mem x (Carrier V) → V.mem y (Carrier V) → op V M x y = host V E F x y

theorem build (a : Law V E) (h : ¬ Trivial V E)
    (s : V.Product V.omegaTwo V.omegaTwo B) (d : Palette.Universal V B V.omegaTwo F) :
    ∃ M, Object V E (Carrier V) (base V) M ∧ Presents V E F M := by
  obtain ⟨M,r⟩ := tabulate (hostDF V E F) (host_closed s d E)
  have v := represents r.table
  have c := v.closed
  have z : Presents V E F M := fun _ _ p q => (v.same p q).symm.trans (r.same p q)
  have l : Triple V (Carrier V) (base V) (op V M) := by
    intro x y t b g f
    rw [z (c b g) f,z b g]
    exact left V E F _ t
  refine ⟨M,classify a ⟨h,?_,?_,?_⟩ r.table ?_ ⟨atom_mem (zero_two V),?_⟩ l,z⟩
  · intro p x y b g
    rw [z b g,host,ite_eq_right (fun w => w.2.2.1 p)]
  · intro p x b
    rw [z b b,host,ite_eq_right (fun w => w.2.2.2.1 p rfl)]
  · intro p x y b g
    rw [z b g,z g b,host_symm p]
  · intro x y t b g f
    rw [l b g f,z b (c g f),z g f]
    exact (right V E F _ x).symm
  intro x b
  have o := atom_mem (zero_two V)
  rw [z o b,z b o]
  exact ⟨left V E F _ _,right V E F _ _⟩

end Nil
end Interval
end IU1636.Relative
