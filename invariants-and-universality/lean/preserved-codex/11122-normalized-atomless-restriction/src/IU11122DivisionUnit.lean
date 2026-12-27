import IU11122DivisionCut

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- A fine enough internal mesh gives a bracket with lower index
strictly larger than the prescribed numerator A. -/
theorem division_bracket (cm : Cut V.toSets m) (ne : m ≠ V.empty) (A : N V) :
    ∃ i j : N V, 0 < j ∧ A < i ∧ V.mem (frac i j) m ∧ ¬ V.mem (frac (i+1) j) m := by
  obtain ⟨q,mq⟩ := inhabited_of_ne (V := V) ne
  obtain ⟨p,d,pp,pd,rfl⟩ := read_pos (cm.2.1 _ mq).1
  let j := (A+1)*d
  have pj : 0 < j := times_pos (next_pos A) pd
  have mem : V.mem (frac (A+1) j) m := by
    by_contra no
    have lt := strict_cross cm pd pj mq no (next_pos A)
    have le : j ≤ p*j := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ge_one pp) pj.le
    exact lt.not_ge le
  have lt : A < idx V m j := step_le.mp (below_max cm pj mem)
  exact ⟨_,j,pj,lt,(below_grid cm pj).resolve_left ((N.nonneg _).trans_lt lt).ne',
    over_grid cm pj⟩

/-- Dividing a nonempty cut by itself gives exactly the unit cut. -/
theorem division_unit (cm : Cut V.toSets m) (ne : m ≠ V.empty)
    (div : CutDivision V m m u) : UnitOne V.toSets u := by
  intro r
  constructor
  · intro mem
    have pr := ((div _).mp mem).1
    refine ⟨pr,?_⟩
    obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
    obtain ⟨i,j,pi,pj,no,h⟩ := (division_frac div pa pd).mp mem
    have lt := strict_cross cm (times_pos pd pj) pj h no pi
    apply (frac_lt (A := a) (C := 1) pd N.one_pos).mpr
    rw [mul_one,one_mul]
    apply (times_iff (times_pos pi pj)).mp
    calc
      _ = a*i*j := by ring
      _ < i*(d*j) := lt
      _ = _ := by ring
  rintro ⟨pr,lt⟩
  obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
  have ad := (frac_lt (A := a) (C := 1) pd N.one_pos).mp lt
  rw [one_mul,mul_one] at ad
  obtain ⟨i,j,pj,ai,mem,no⟩ := division_bracket cm ne a
  have low : a*(i+1) < i*d := calc
    _ = a*i+a := by ring
    _ < a*i+i := plus_strict ai _
    _ = (a+1)*i := by ring
    _ ≤ d*i := mul_le_mul_of_nonneg_right (step_le.mpr ad) (N.nonneg i)
    _ = _ := mul_comm _ _
  refine (division_frac div pa pd).mpr ⟨_,_,next_pos i,pj,no,
    cm.2.2 _ _ (positive (times_pos pa (next_pos i)) (times_pos pd pj)) mem
      ((frac_lt (times_pos pd pj) pj).mpr ?_)⟩
  rw [← mul_assoc i d j]
  exact times_lt low pj

/-- Shrinking an upper bound while keeping it outside m preserves
a product membership witness. Equal fraction codes are allowed. -/
theorem division_shrink (cx : Cut V.toSets x) (pa : 0 < A) (pd : 0 < D)
    (pi : 0 < I) (pj : 0 < J) (pl : 0 < L)
    (le : I*L ≤ K*J) (mem : V.mem (frac (A*K) (D*L)) x) :
    V.mem (frac (A*I) (D*J)) x := by
  by_contra no
  have lt := strict_cross cx (times_pos pd pl) (times_pos pd pj) mem no (times_pos pa pi)
  apply lt.not_ge
  calc
    _ = I*L*(A*D) := by ring
    _ ≤ K*J*(A*D) := mul_le_mul_of_nonneg_right le (N.nonneg _)
    _ = _ := by ring

end
end IU11122
