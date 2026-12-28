import BasicPrograms1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

variable {p : GateFrame M a b Y}

include U in
theorem ProgramFamily.algebra (h : ProgramFamily p Z) : CylinderAlgebra M Y Z := by
  refine ⟨fun _ i => ((h.sets _).mp i).2.1,?_,fun _ i => h.compl U i,fun _ m f => h.join U m f⟩
  intro n i l
  obtain ⟨m,t⟩ := basic_mem U p.pow.1 (U.down p.wm i) l
  have k := (h.sets _).mpr ⟨compl_mem U p.pow.1 m,fun _ r => (mem_sep.mp r).1,
    cylinder_program U p i l⟩
  exact square_double t ▸ h.compl U k

include U in
theorem borel_program (p : GateFrame M a b Y) (sz : Below M Y b)
    (h : SquareBorelSet M Y A) : Programmed a Y p.V p.T A := by
  obtain ⟨Z,zm,e⟩ := programmed_set U p
  have z : ProgramFamily p Z := ⟨zm,e,sz⟩
  exact ((e A).mp (h.2.2 _ zm (z.algebra U))).2.2

theorem borel_bridge (B : Ground M l) {t N} (v : Levels M l a b c t) (U : Space N)
    (inc : M ⊆ N) (m : DisplayLow N a b c) (p : Pow N omega Y)
    (h : BorelDecoder N Y D) : BorelSquare N Y D := by
  obtain ⟨k⟩ := frame_exists B v U inc m p
  obtain ⟨_,e,j,_⟩ := equal_pow m.2.2.2.1 p U
  refine ⟨h.2.1,h.1,?_⟩
  intro n i
  apply programmed_bit k h.2.1 (borel_program U k ⟨_,e,j⟩ (h.2.2 _ i))
  intro x a y b
  exact rel_mem.trans ((and_iff_right a).trans (and_iff_right b))

def NoBorelDecoder (N : ZFSet.{u}) :=
  ¬ ∃ Y D, Pow N omega Y ∧ UniversalSquare N Y D ∧ BorelDecoder N Y D

theorem AbstractOutcome.no_borel (B : Ground M l) {t N} (v : Levels M l a b c t) (U : Space N)
    (inc : M ⊆ N) (h : AbstractOutcome N a b c) : NoBorelDecoder N := by
  rintro ⟨_,_,y,d,a⟩
  exact h.2.2 ⟨_,_,y,d,borel_bridge B v U inc h.1 y a⟩

end IU1634.Internal
