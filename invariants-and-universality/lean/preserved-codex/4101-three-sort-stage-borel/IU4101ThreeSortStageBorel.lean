import IU4101ThreeSortRowBorel
import IU4101ThreeSortNormal

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101SignedBasis
open IU4101ThreeSortStage IU4101ThreeSortRun IU4101ThreeSortNormal IU4101ThreeSortRowBorel
open IU4101ThirdRecordBorel IU4101ThirdRecords IU4101ThreeSortJoint IU4101TwoSortStageBorel
open IU4101BottomRecords IU4101FirstSuccessorRecords IU4101LookupPoolAlignment IU4101ChartLift Classical
noncomputable section
namespace IU4101ThreeSortStageBorel
universe u
variable {M : Model.{u}} {C R : M.obj}
set_option maxHeartbeats 23000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem target_graph (P : RawPlan M) (basis : Refined P C R)
    {V : M.obj → N M → Prop} [∀ x n, Decidable (V x n)]
    (b : Presented R P.X V) (fallback : N M) :
    Presented R P.X (fun x q => hi q = if V x (lo q) then lo q else fallback) := by
  have valid := b.pull (f:=lo) (fun d => d.lo)
  have same := Presented.static P basis (B:=fun q => hi q = lo q) (fun d => d.hi.eq d.lo)
  have alt := Presented.static P basis (B:=fun q => hi q = fallback) (fun d => d.hi.eq (Num.const fallback))
  refine ((valid.and same).or (valid.neg.and alt)).congr (fun x _ q => ?_)
  by_cases h : V x (lo q) <;> simp [h]

theorem actual_legal (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) :
    Presented e.B e.P.X (fun x q => Legal e x q) := by
  obtain ⟨mid,midV⟩ := upper_equality_and_valid (oldParams e) basis za ia zv si
  let low := (distinct_borel (bottom_equality (oldParams e) basis raw za zv)).pull (f:=frontL) (fun d => d.lo)
  let middle := (distinct_borel mid).pull (f:=frontU) (fun d => d.hi.lo)
  let middleV := (all_entries midV).pull (f:=frontU) (fun d => d.hi.lo)
  let top := (distinct_borel (actual_packed2_equality e.P basis za ia ja zv si sj)).pull
    (f:=frontT) (fun d => d.hi.hi.lo)
  let topV := (all_entries (actual_valid2 (j:=e.j) e.P basis za ia zv si)).pull (f:=frontT) (fun d => d.hi.hi.lo)
  let row := (actual_candidate_row e basis raw za ia ja zv si sj).pull
    (f:=fun v => cp v (signedRow v)) (fun d => d.cp d.hi.hi.hi.lo)
  refine ((low.and (middle.and (middleV.and (top.and topV)))).and row).congr (fun x _ q => ?_)
  simpa only [lo_cp,hi_cp,Clean,oldParams] using (legal_iff e (x:=x) raw za ia ja zv si sj q).symm

theorem actual_start (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) :
    Presented e.B e.P.X (fun x q => Starts e x (lo q) (hi q)) := by
  have a := (actual_legal e basis raw za ia ja zv si sj).pull (f:=hi) (fun d => d.hi)
  have b := Presented.static e.P basis (B:=fun q => Included e (signedRow (hi q)) (lo q))
    (fun d => included_code e d.hi.hi.hi.hi.lo d.lo)
  exact a.and b

theorem actual_step (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) :
    Presented e.B e.P.X (fun x q => Transition e x (lo (lo q)) (hi (lo q)) (hi q)) := by
  obtain ⟨mid,midV⟩ := upper_equality_and_valid (oldParams e) basis za ia zv si
  let u := fun a : N M => hi (lo a)
  let n := fun a : N M => lo (lo (lo a))
  let p := fun a : N M => hi (lo (lo a))
  let q₀ := fun a : N M => lo (hi a)
  let q₁ := fun a : N M => hi (hi a)
  have l := (actual_legal e basis raw za ia ja zv si sj).pull (f:=u) (fun d => d.lo.hi)
  have f := Presented.static e.P basis (B:=fun a => Fixed e (n a) (p a) (u a))
    (fun d => fixed_code e d.lo.lo.lo d.lo.lo.hi d.lo.hi)
  have o₀ := (occurs_borel (bottom_equality (oldParams e) basis raw za zv)).pull
    (f:=fun a => cp (frontL (u a)) (n a)) (fun d => d.lo.hi.lo.cp d.lo.lo.lo)
  have o₁ := (occurs_borel mid).pull (f:=fun a => cp (frontU (u a)) (q₀ a))
    (fun d => d.lo.hi.hi.lo.cp d.hi.lo)
  have o₂ := (occurs_borel (actual_packed2_equality e.P basis za ia ja zv si sj)).pull
    (f:=fun a => cp (frontT (u a)) (q₁ a)) (fun d => d.lo.hi.hi.hi.lo.cp d.hi.hi)
  have t₀ : Presented e.B e.P.X (fun x q => hi q = midTarget e.z e.i x (lo q)) :=
    target_graph e.P basis midV _
  have t₁ : Presented e.B e.P.X (fun x q => hi q = topTarget e.z e.i e.j x (lo q)) :=
    target_graph e.P basis (actual_valid2 e.P basis za ia zv si) _
  have t₀' := t₀.pull (f:=fun a => cp (n a) (q₀ a)) (fun d => d.lo.lo.lo.cp d.hi.lo)
  have t₁' := t₁.pull (f:=fun a => cp (n a) (q₁ a)) (fun d => d.lo.lo.lo.cp d.hi.hi)
  refine ((l.and (f.and (o₀.and (o₁.and (o₂.and (t₀'.and t₁')))))).exists_where
    (Rel:=fun q a => q = lo a) (fun q a => q.eq a.lo)).congr (fun x _ q => ?_)
  rw [transition_iff]
  constructor
  · rintro ⟨a,rfl,l,f,ol,um,ut,m,t⟩
    simp only [n,p,u,q₀,q₁,lo_cp,hi_cp,oldParams] at *
    exact ⟨l,f,ol,m ▸ um,t ▸ ut⟩
  · rintro ⟨l,f,ol,um,ut⟩
    let m := midTarget e.z e.i x (lo (lo q))
    let t := topTarget e.z e.i e.j x (lo (lo q))
    refine ⟨cp q (cp m t),(lo_cp _ _).symm,?_⟩
    simp only [n,p,u,q₀,q₁,lo_cp,hi_cp,oldParams]
    exact ⟨l,f,ol,um,ut,rfl,rfl⟩

end IU4101ThreeSortStageBorel
