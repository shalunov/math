import IU881MarkedLaw
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}

theorem subChain (a : M.sub X Y) (b : M.sub Y Z) : M.sub X Z := fun i t => b i (a i t)
theorem subId (X : M.obj) : M.sub X X := fun _ h => h
theorem subNil (X : M.obj) : M.sub M.empty X := fun t h => (M.empty_spec t h).elim
theorem eqSub (a : M.sub X Y) (b : M.sub Y X) : X = Y := M.ext _ _ fun i => ⟨a i,b i⟩

theorem mulRight (x : M.mem X (NumberCuts M)) (y : M.mem Y (NumberCuts M))
    (z : M.mem Z (NumberCuts M)) (h : M.sub X Y) :
    M.sub (CutMul M X Z) (CutMul M Y Z) := by
  rw [cutMul_comm x z,cutMul_comm y z]
  exact cut_left_scale_mono z x y h

theorem mulSum (x : M.mem X (NumberCuts M)) (y : M.mem Y (NumberCuts M))
    (z : M.mem Z (NumberCuts M)) :
    CutMul M (CutAdd M X Y) Z = CutAdd M (CutMul M X Z) (CutMul M Y Z) := by
  rw [cutMul_comm (cutAdd_mem x y) z,cut_left_distrib z x y,cutMul_comm z x,cutMul_comm z y]

theorem unitMul (x : M.mem X (NumberCuts M)) : CutMul M (CutOne M) X = X := by
  rw [cutMul_comm (cutOne_mem M) x,cut_mul_one x]

theorem weakMul (x : M.mem X (NumberCuts M)) (y : M.mem Y (NumberCuts M))
    (b : M.sub Y (CutOne M)) : M.sub (CutMul M X Y) X := by
  have h := cut_left_scale_mono x y (cutOne_mem M) b
  rwa [cut_mul_one x] at h

def dyQ (m i : N M) : QPos M := ⟨S i,pow m,ltS.mpr (zle _),pow_pos _⟩
def mesh (m : N M) := RationalCut M (dyQ m 0)
def gridCut (m i : N M) :=
  if i = 0 then M.empty else RationalCut M (dyQ m (pred i))

theorem mesh_mem (m : N M) : M.mem (mesh m) (NumberCuts M) := rationalCut_mem _
theorem grid_mem (m i : N M) : M.mem (gridCut m i) (NumberCuts M) := by
  unfold gridCut; split
  · exact numerical_zero M
  exact rationalCut_mem _

theorem dyV (b : Num A i) (c : Num A j) :
    V A (fun t => qCode (dyQ (i t) (j t))) := (c.s.cp (stretchD (Num.const 1) b)).v

theorem gridV (b : Num A i) (c : Num A j) : V A (fun t => gridCut (i t) (j t)) := by
  have v := vRationalCutRead (dyV b c.pred)
  simp only [qRead_code] at v
  exact V.ite (c.eq (Num.const 0)) (V.const _) v

theorem grid_zero (m : N M) : gridCut m 0 = M.empty := ite_eq_left rfl
theorem grid_next (m i : N M) : gridCut m (S i) = RationalCut M (dyQ m i) := by
  rw [gridCut,ite_eq_right (sn i),pred_s]

theorem grid_step (m i : N M) : gridCut m (S i) = CutAdd M (gridCut m i) (mesh m) := by
  rcases casesN i with rfl|⟨j,rfl⟩
  · rw [grid_next,grid_zero,cutAdd_comm (numerical_zero M) (mesh_mem m),cut_add_zero (mesh_mem m)]
    rfl
  rw [grid_next,grid_next,mesh,cut_add_rational]
  apply rationalCut_congr
  change IU862.Native.Arithmetic.times (S (S j)) (IU862.Native.Arithmetic.times (pow m) (pow m)) =
    IU862.Native.Arithmetic.times (plus (IU862.Native.Arithmetic.times (S j) (pow m)) (IU862.Native.Arithmetic.times 1 (pow m))) (pow m)
  rw [one_mul,← succ_mul,IU862.Native.Arithmetic.mul_assoc]

theorem grid_top (m : N M) : gridCut m (pow m) = CutOne M := by
  have d : pow m ≠ 0 := Ne.symm (ne_of_lt (pow_pos _))
  rcases casesN (pow m) with k|⟨j,h⟩
  · exact (d k).elim
  rw [h,grid_next]
  apply rationalCut_congr
  change IU862.Native.Arithmetic.times (S j) 1 = IU862.Native.Arithmetic.times 1 (pow m)
  rw [mul_one,one_mul,h]

theorem grid_lt (m i : N M) : QLt (dyQ m i) (dyQ m (S i)) :=
  mul_strict_of_pos_right (pow_pos m) (next _)

theorem pow_above (n : N M) : n < pow n := by
  apply D.ind (r:=fun i => i < pow i) _ (pow_pos 0) _ n
  · have d := Num.norm (V.root M)
    exact d.lt (stretchD (Num.const _) d)
  intro i ih
  have g := strictR (pow i) (pow_pos i)
  rw [p0] at g
  exact llt (Sle.mpr ih) (by simp only [pow,stretch_s]; exact g)

theorem mesh_small (q : QPos M) : QLt (dyQ q.den 0) q := by
  change IU862.Native.Arithmetic.times 1 q.den < IU862.Native.Arithmetic.times q.num (pow q.den)
  rw [one_mul]
  rcases (show (1 : N M) ≤ q.num from Sle.mpr q.num_pos) with t|t
  · rw [← t,one_mul]
    exact pow_above _
  have h := mul_strict_of_pos_right (pow_pos q.den) t
  rw [one_mul] at h
  exact trans (pow_above _) h

theorem rat_mono {q r : QPos M} (h : QLt q r) : M.sub (RationalCut M q) (RationalCut M r) :=
  rational_cut_below_positive (rationalCut_mem _) ((rationalCut_has _ _).mpr h)

theorem mesh_half (m : N M) : CutAdd M (mesh (S m)) (mesh (S m)) = mesh m := by
  have h : dyQ (S m) 0 = qHalf (dyQ m 0) := by
    unfold dyQ qHalf
    simp only [pow,stretch_s]
  rw [mesh,mesh,h,cut_add_rational,rationalCut_congr (q_half_pair _)]

theorem mesh_close (x : M.mem X (NumberCuts M)) (y : M.mem Y (NumberCuts M))
    (h : ∀ m : N M, M.sub X (CutAdd M Y (mesh m))) : M.sub X Y := by
  intro t z
  have d := qCode_read (((numerical_cut_spec _).mp x).1 _ z)
  let q := qRead M t
  have a : cutHas X q := by rwa [cutHas,d]
  rw [← d]
  apply Classical.byContradiction
  intro no
  obtain ⟨r,b,l⟩ := numerical_cut_round x a
  let g := qSub r q l
  have v := rational_not_mem (q:=q) y no
  have u := cut_add_mono y (mesh_mem g.den) (rationalCut_mem q) (rationalCut_mem g)
    v (rat_mono (mesh_small g))
  rw [cut_add_rational,rationalCut_congr (qEq_trans (q_add_comm q g) (q_sub_add r q l))] at u
  exact qLt_irrefl r ((rationalCut_has _ _).mp (u _ (h g.den _ b)))
end IU881.Freeze
