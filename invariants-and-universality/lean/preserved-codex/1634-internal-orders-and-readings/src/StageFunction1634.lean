import CylinderTests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

variable (U : Space M) {W Y D : ZFSet.{u}}

def TruthBit (M W n x y : ZFSet.{u}) := StageTest M omega digits ∅ one W n x y

def StageFunction (M W Y D : ZFSet.{u}) :=
  Pow M omega Y ∧ D ∈ M ∧ IsFunc (prod Y Y) Y D ∧
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ t, pair (pair x y) t ∈ D →
      ∀ n ∈ omega, n ∈ t ↔ TruthBit M W n x y

include U in
theorem form_function (hw : omega ∈ M) (hb : digits.{u} ∈ M) (hW : W ∈ M) :
    ∃ Y D, StageFunction M W Y D := by
  obtain ⟨Y,hY,k⟩ := U.power hw
  let D := relation (prod Y Y) Y (OnSquare M omega digits ∅ one W)
  have v := (((two (U.down hb one_digit) hW).cons (U.down hb zero_digit)).cons hb).cons hw
  have s := (v.cons hY).cons (U.prod hY hY)
  have hD : D ∈ M := relation_mem U (U.prod hY hY) hY v
    (squareTest U (parameter s 2).up.up (parameter s 3).up.up (parameter s 4).up.up
      (parameter s 5).up.up (parameter s 6).up.up Slot.new.up Slot.new)
  have word (x y t) (h : pair (pair x y) t ∈ D) : Word M omega digits ∅ one W x y t := by
    obtain ⟨_,_,a,_,b,_,e,l⟩ := rel_mem.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact l
  refine ⟨Y,D,⟨hY,k⟩,hD,⟨fun _ h => (mem_sep.mp h).1,?_⟩,fun x _ y _ => word x y⟩
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
  have xm := U.down hY hx
  have ym := U.down hY hy
  have a := (v.cons ym).cons xm
  obtain ⟨t,ht,l⟩ := select U hw a (stageTest U (parameter a 2) (parameter a 3)
    (parameter a 4) (parameter a 5) (parameter a 6) input (parameter a 0) (parameter a 1))
  have ht' : pair (pair x y) t ∈ D := rel_mem.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,
    (k _).mpr ⟨ht,fun n m => ((l n).mp m).1⟩,x,xm,y,ym,rfl,
    fun n hn => (l n).trans (and_iff_right hn)⟩
  refine ⟨t,ht',fun r hr => ZFSet.ext fun n => ?_⟩
  have sub {z} (hz : pair (pair x y) z ∈ D) : z ⊆ omega := ((k _).mp (rel_mem.mp hz).2.1).2
  exact ⟨fun m => (word _ _ _ ht' n (sub hr m)).mpr ((word _ _ _ hr n (sub hr m)).mp m),
    fun m => (word _ _ _ hr n (sub ht' m)).mpr ((word _ _ _ ht' n (sub ht' m)).mp m)⟩


end IU1634.Internal
