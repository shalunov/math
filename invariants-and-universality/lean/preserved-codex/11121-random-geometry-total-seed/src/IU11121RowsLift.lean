import IU11121RowsPositive
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem carry_cut (R : RandomOver V W k) (h : Cut V.toSets x) : Cut W.toSets (R.old x) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨b,p,n⟩ := h.1
    exact ⟨_,(old_positive R _).mpr p,mt (lift_mem R _ _).mp n⟩
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := (R.membership _ _).mp hz
    obtain ⟨p,r,m,lt⟩ := h.2.1 _ hq
    exact ⟨(old_positive R _).mpr p,_,(lift_mem R _ _).mpr m,(old_rat_lt R _ _).mpr lt⟩
  intro a b pa mb lt
  obtain ⟨q,pq,rfl⟩ := positive_old R pa
  obtain ⟨r,mr,rfl⟩ := (R.membership _ _).mp mb
  exact (lift_mem R _ _).mpr (h.2.2 _ _ pq mr ((old_rat_lt R _ _).mp lt))

theorem carry_idx (R : RandomOver V W k) (cx : Cut V.toSets x) (hm : 0 < M) :
    idx W (R.old x) (num R M) = num R (idx V x M) := by
  apply Eq.symm
  apply grid_eq (carry_cut R cx) ((num_pos R).mpr hm)
  let a := (idx V x M).val
  change Grid W (R.old x) (R.old M.val) (R.old a)
  unfold Grid
  rw [old_num,← lift_empty R,← lift_ordered R,← lift_succ R,← lift_ordered R,lift_mem,lift_mem]
  have h := idx_spec cx hm
  exact ⟨h.1,h.2.1.imp_left (congrArg R.old),h.2.2⟩

theorem carry_sum (R : RandomOver V W k)
    (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (h : Add V.toSets x y z) : Add W.toSets (R.old x) (R.old y) (R.old z) := by
  have est (u : N W) (hu : 0 < u) :
      idx W (R.old x) u + idx W (R.old y) u ≤ idx W (R.old z) u + 1 ∧
      idx W (R.old z) u ≤ idx W (R.old x) u + idx W (R.old y) u + 2 := by
    obtain ⟨m,rfl⟩ := num_onto R u
    have hm := (num_pos R).mp hu
    have e := sum_grid cx cy cz h hm
    rw [← num_le R,← num_le R (a := idx V z m)] at e
    simp only [num_add,num_one,num_two] at e
    rw [carry_idx R cx hm,carry_idx R cy hm,carry_idx R cz hm]
    exact e
  exact grid_sum (carry_cut R cx) (carry_cut R cy) (carry_cut R cz) 1 2
    (fun m hm => (est m hm).1) (fun m hm => (est m hm).2)

theorem carry_product (R : RandomOver V W k) {z' : W.obj}
    (h : CutProduct V x y z) (h' : CutProduct W (R.old x) (R.old y) z') :
    R.old z = z' := by
  have read (q) (pq : PosRat V.toSets q) : V.mem q z ↔ W.mem (R.old q) z' := by
    obtain ⟨a,b,pa,pb,rfl⟩ := read_pos pq
    rw [num_frac,h.2.2.2 a b pa pb,h'.2.2.2 _ _ ((num_pos R).mpr pa) ((num_pos R).mpr pb)]
    constructor
    · rintro ⟨m,hm,lt⟩
      refine ⟨_,(num_pos R).mpr hm,?_⟩
      rw [carry_idx R h.1 hm,carry_idx R h.2.1 hm,← num_mul,← num_mul,← num_mul,← num_mul,num_lt]
      exact lt
    rintro ⟨u,hu,lt⟩
    obtain ⟨m,rfl⟩ := num_onto R u
    have hm := (num_pos R).mp hu
    rw [carry_idx R h.1 hm,carry_idx R h.2.1 hm,← num_mul,← num_mul,← num_mul,← num_mul,num_lt] at lt
    exact ⟨m,hm,lt⟩
  apply W.laws.ext
  intro q
  constructor
  · intro m
    obtain ⟨v,mv,rfl⟩ := (R.membership _ _).mp m
    exact (read v (h.2.2.1.2.1 _ mv).1).mp mv
  intro m
  obtain ⟨v,pv,rfl⟩ := positive_old R (h'.2.2.1.2.1 _ m).1
  exact (lift_mem R _ _).mpr ((read v pv).mpr m)

end
end IU11121.Spectra.FreshRows
