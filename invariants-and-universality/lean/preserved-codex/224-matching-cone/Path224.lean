import Run224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {y w v i B : M.obj} {n m : N M}

/-- Glue all finite greedy runs by uniqueness, with no exterior recursion. -/
theorem through_closed (ad : AD M) (c : CountableIn M I) (dy : DegreesAt M I y)
    (closed : Sealed M I K) (start : Good M I K M.empty M.empty)
    (g : Passes M I K b y) :
    ∃ r, IU222FO.Rows M I r ∧ M.mem r K ∧ draw M I b r = y := by
  obtain ⟨e,q⟩ := c
  obtain ⟨B,hB⟩ := seeds ad q dy
  have run := finite_run q g hB start
  let At := fun i z => ∃ n : N M, ∃ w, Run M I e K b y B n w ∧
    M.mem i (front M I e n) ∧ z = (IU222FO.row M w i).v
  let a := fun i => view M (pick M.empty (At i))
  have v : RV (base M) a := by
    apply RV.view
    apply V.pick (r:=At) (V.const _)
    unfold At IU222FO.row
    apply D.exN
    apply D.ex
    exact (runD (Num.norm (V.last _)).up (V.last _)).and
      ((((V.root M).up.up.up).mem (frontD (Num.norm (V.last _)).up)).and
        ((V.last _).up.up.eq (RV.view ((V.last _).rd (V.root M).up.up.up)).v))
  let r := rowsOf M I a
  have at_i {n : N M} {w i} (p : Run M I e K b y B n w) (hi : M.mem i (front M I e n)) :
      IU222FO.row M r i = IU222FO.row M w i := by
    have t : pick M.empty (At i) = (IU222FO.row M w i).v := by
      apply pick_spec (p:=At i) ⟨n,w,p,hi,rfl⟩
      rintro _ ⟨m,u,l,h,rfl⟩
      exact congrArg Real.v (consistent l p h hi)
    unfold r; rw [row_rowsOf v ((front_mem _).mp hi).1]
    unfold a; rw [t,view_eq]
  have hr : IU222FO.Rows M I r := rows_rowsOf v
  refine ⟨r,hr,closed r hr ?_,?_⟩
  · intro F hF
    obtain ⟨n,sub⟩ := front_cofinal e hF
    obtain ⟨w,_,p⟩ := run n
    have t : ∃ z, M.mem (splice M I (front M I e n) w z) K :=
      byContradiction fun no => p.1 (typical_all (fun z _ u => no ⟨z,u⟩))
    obtain ⟨z,hz⟩ := t
    refine ⟨_,hz,fun j hj => ?_⟩
    rw [splice_at (hF.1 j hj),ite_eq_left (sub j hj),at_i p (sub j hj)]
  apply array_eq (drawn _ _ _ _) dy.1
  intro j hj
  obtain ⟨w,_,p⟩ := run (S (serial M e j))
  have s := (front_mem (n:=S (serial M e j)) (e:=e) j).mpr ⟨hj,next _⟩
  rw [X,at_i p s]
  exact (p.2 j s).1

theorem compact_tests (ad : AD M) (c : CountableIn M I) {E : M.obj}
    (h : Typical M I (fun r => M.mem (draw M I b r) E)) :
    ∃ K, ∀ y, DegreesAt M I y → Passes M I K b y → M.mem y E := by
  obtain ⟨K,hK,u,a⟩ := compact_rows ad c (P:=fun r => M.mem (draw M I b r) E)
    (fun e => fun x => (d_draw (V.const _) (V.const _) (sampleD x _ _)).mem (V.const _)) h
  refine ⟨K,fun y dy g => ?_⟩
  obtain ⟨r,_,hr,rfl⟩ := through_closed ad c dy hK u g
  exact a r hr

end Joined224
