import IntervalSeed1636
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

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}
open scoped Classical
namespace Seed
variable (s : Seed V)

theorem base :
    ∃ A, s.Has A ∧ (∀ x, V.mem x A → V.Map x (grid V) s.X) ∧ V.AtMost A V.omegaTwo := by
  obtain ⟨A0,a0,b0⟩ := image_family s.leftP_df V.omegaTwo
  obtain ⟨A1,a1,b1⟩ := image_family s.zeroP_df V.omegaTwo
  obtain ⟨A2,a2,b2⟩ := image_family s.rightP_df V.omegaTwo
  obtain ⟨A3,a3,b3⟩ := image_family s.endW_df V.omegaTwo
  obtain ⟨A4,a4,b4⟩ := image_family s.endU_df V.omegaTwo
  obtain ⟨A5,a5,b5⟩ := image_family s.ctrlA_df V.omegaTwo
  obtain ⟨A6,a6,b6⟩ := image_family s.ctrlC_df V.omegaTwo
  obtain ⟨A7,a7,b7⟩ := image_family s.ctrlT_df V.omegaTwo
  refine ⟨(join V (join V (join V A0 A1) (join V A2 A3)) (join V (join V A4 A5) (join V A6 A7))),?_,?_,(join_bound (inf_two V) (join_bound (inf_two V) (join_bound (inf_two V) b0 b1) (join_bound (inf_two V) b2 b3)) (join_bound (inf_two V) (join_bound (inf_two V) b4 b5) (join_bound (inf_two V) b6 b7)))⟩
  · constructor
    · intro i hi
      simp only [join_iff]
      exact Or.inl (Or.inl (Or.inl ((a0 _).mpr ⟨i,hi,rfl⟩)))
    · intro i hi
      simp only [join_iff]
      exact Or.inl (Or.inl (Or.inr ((a1 _).mpr ⟨i,hi,rfl⟩)))
    · intro i hi
      simp only [join_iff]
      exact Or.inl (Or.inr (Or.inl ((a2 _).mpr ⟨i,hi,rfl⟩)))
    · intro i hi
      simp only [join_iff]
      exact Or.inl (Or.inr (Or.inr ((a3 _).mpr ⟨i,hi,rfl⟩)))
    · intro i hi
      simp only [join_iff]
      exact Or.inr (Or.inl (Or.inl ((a4 _).mpr ⟨i,hi,rfl⟩)))
    · intro i hi
      simp only [join_iff]
      exact Or.inr (Or.inl (Or.inr ((a5 _).mpr ⟨i,hi,rfl⟩)))
    · intro i hi
      simp only [join_iff]
      exact Or.inr (Or.inr (Or.inl ((a6 _).mpr ⟨i,hi,rfl⟩)))
    · intro i hi
      simp only [join_iff]
      exact Or.inr (Or.inr (Or.inr ((a7 _).mpr ⟨i,hi,rfl⟩)))
  intro x h
  simp only [join_iff] at h
  rcases h with ((h|h)|(h|h))|((h|h)|(h|h))
  · obtain ⟨i,_,rfl⟩ := (a0 _).mp h
    exact s.leftP_map _
  · obtain ⟨i,_,rfl⟩ := (a1 _).mp h
    exact s.zeroP_map _
  · obtain ⟨i,_,rfl⟩ := (a2 _).mp h
    exact s.rightP_map _
  · obtain ⟨i,_,rfl⟩ := (a3 _).mp h
    exact s.endW_map _
  · obtain ⟨i,_,rfl⟩ := (a4 _).mp h
    exact s.endU_map _
  · obtain ⟨i,_,rfl⟩ := (a5 _).mp h
    exact s.ctrlA_map _
  · obtain ⟨i,_,rfl⟩ := (a6 _).mp h
    exact s.ctrlC_map _
  · obtain ⟨i,_,rfl⟩ := (a7 _).mp h
    exact s.ctrlT_map _

theorem generate (g : Binary V ν) (c : OnSet V s.X ν) :
    ∃ Y, s.Has Y ∧ V.AtMost Y V.omegaTwo ∧ (∀ x, V.mem x Y → V.Map x (grid V) s.X) ∧
      OnSet V Y s.prod ∧ OnSet V Y (powerOp V (grid V) ν) := by
  obtain ⟨A,m,h,b⟩ := s.base
  obtain ⟨Y,y,z⟩ := small_subpower s.bin s.cl g c h b
  exact ⟨Y,m.mono y,z⟩

end Seed
end Multiplication
end Interval
end IU1636.Relative
