import DDNativePhysicalGridReadout
set_option warningAsError true
open ToralAbC Set
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration

theorem coordinateIndex_mul_div (s r : Pos) (z : Circle) :
    (coordinateIndex ⟨s.val*r.val, Nat.mul_pos s.property r.property⟩ z).val / r.val =
      (coordinateIndex s z).val := by
  let P : Pos := ⟨s.val*r.val, Nat.mul_pos s.property r.property⟩
  let i := coordinateIndex P z
  let j : Fin s.val := ⟨i.val/r.val,
    (Nat.div_lt_iff_lt_mul r.property).mpr i.isLt⟩
  have hi := (coordinateIndex_iff P z i).mp rfl
  have hs : (0:ℝ) < s.val := Nat.cast_pos.mpr s.property
  have hr : (0:ℝ) < r.val := Nat.cast_pos.mpr r.property
  have hlow : (j.val : ℝ)*r.val ≤ i.val := by
    exact_mod_cast Nat.div_mul_le_self i.val r.val
  have hhigh : (i.val:ℝ)+1 ≤ (j.val+1)*r.val := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_of_div_lt (show i.val/r.val < j.val+1 by
      change j.val < j.val+1; omega) r.property)
  have hl : (j.val : ℝ) < circleCoordinate z * s.val := by
    have h' : (j.val : ℝ)*r.val < circleCoordinate z * s.val * r.val := by
      apply lt_of_le_of_lt hlow
      simpa only [P,Nat.cast_mul,mul_assoc] using hi.1
    exact lt_of_mul_lt_mul_of_nonneg_right h' hr.le
  have hh : circleCoordinate z * s.val ≤ (j.val : ℝ)+1 := by
    have h' : circleCoordinate z * s.val * r.val ≤ ((j.val:ℝ)+1)*r.val := by
      apply le_trans _ hhigh
      simpa only [P,Nat.cast_mul,mul_assoc] using hi.2
    exact le_of_mul_le_mul_right h' hr
  exact (congrArg Fin.val ((coordinateIndex_iff s z j).mpr ⟨hl,hh⟩)).symm

#print axioms coordinateIndex_mul_div
end ToralAbC.Nested.DualGauge.Native

namespace ToralAbC.Nested.DualGauge.Native

theorem physicalChart_succ_coarse_eq (T : Trees) (e : Tolerances) (n : ℕ) (x y : Torus)
    (h : actualGridAddress T e (n+1) x = actualGridAddress T e (n+1) y) :
    let G := (entryAt T e n).instruction.grid e
    let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
    (coordinateIndex p (physicalChart T e (n+1) x).1,
      coordinateIndex G.s (physicalChart T e (n+1) x).2) =
      (coordinateIndex p (physicalChart T e (n+1) y).1,
       coordinateIndex G.s (physicalChart T e (n+1) y).2) := by
  intro G p
  let W : Pos := ⟨copies T e n*(angleAt T e n).q,
    Nat.mul_pos ((route T e).ell e n).property (angleAt T e n).pos⟩
  have hhor : (angleAt T e (n+1)).q = p.val*W.val := by
    rw [(phase_next_qp T e n).1]
    change G.k.val * (copies T e n * (angleAt T e n).q) * (angleAt T e n).q =
      (G.k.val * (angleAt T e n).q) * (copies T e n * (angleAt T e n).q)
    ac_rfl
  have hh := congrArg (fun A => A.1.val) h
  have hv := congrArg (fun A => A.2.val) h
  change (coordinateIndex ⟨_,(angleAt T e (n+1)).pos⟩ (physicalChart T e (n+1) x).1).val =
    (coordinateIndex ⟨_,(angleAt T e (n+1)).pos⟩ (physicalChart T e (n+1) y).1).val at hh
  change (coordinateIndex (phaseAt T e (n+1)).s (physicalChart T e (n+1) x).2).val =
    (coordinateIndex (phaseAt T e (n+1)).s (physicalChart T e (n+1) y).2).val at hv
  have hp : (⟨_,(angleAt T e (n+1)).pos⟩ : Pos) = ⟨_,Nat.mul_pos p.property W.property⟩ :=
    Subtype.ext hhor
  have hs : (phaseAt T e (n+1)).s = G.s := Subtype.ext (phase_next_rows T e n)
  rw [hp] at hh
  rw [hs] at hv
  apply Prod.ext
  · apply Fin.ext
    simpa only [coordinateIndex_mul_div] using congrArg (fun m : ℕ => m/W.val) hh
  · exact Fin.ext hv

#print axioms physicalChart_succ_coarse_eq
end ToralAbC.Nested.DualGauge.Native
