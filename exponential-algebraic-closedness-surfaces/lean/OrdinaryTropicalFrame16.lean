module
public import OrdinaryWallLimit16
public import StrictTropFlatCover14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
variable {n d:ℕ}
def moment (n t:ℕ):Row n:=fun i=>(t:ℤ)^i.val
def curvePoly (z:WeightCone n):Polynomial ℝ:=∑i,monomial i.val (z i)
theorem moment_eval (z:WeightCone n) (t:ℕ):wt (moment n t) z=(curvePoly z).eval (t:ℝ):=by
  simp [moment,wt,curvePoly,eval_finsetSum,mul_comm]
theorem curve_ne {z:WeightCone n} (nz:z≠0):curvePoly z≠0:=by
  intro h
  apply nz;funext j
  have e:=congrArg (fun P:Polynomial ℝ=>P.coeff j.val) h
  simpa [curvePoly,finsetSum_coeff,coeff_monomial,Fin.val_inj] using e

theorem one_integral (Z:Finset (WeightCone n)) (nz:∀z∈Z,z≠0):
    ∃a:Row n,∀z∈Z,wt a z≠0:=by
  let R:=fun z:WeightCone n=>{t:ℕ|(curvePoly z).eval (t:ℝ)=0}
  have f (z) (h:z∈Z):(R z).Finite:=
    ((curvePoly z).finite_setOfPred_isRoot (curve_ne (nz z h))).preimage (Nat.cast_injective (R:=ℝ)).injOn
  obtain ⟨t,nt⟩:=(Z.finite_toSet.biUnion (fun z h=>f z h)).exists_notMem
  exact ⟨moment n t,fun z hz e=>nt (mem_iUnion₂.mpr ⟨z,hz,(moment_eval z t).symm.trans e⟩)⟩

/-- A single integral character frame is injective simultaneously on all
planes of a prescribed finite rational fan. Even real, nonrational
planes are allowed as input; the output is an integral torus map. -/
theorem common_frame (d:ℕ) (S:Finset (Submodule ℝ (WeightCone n))) (r:∀L∈S,finrank ℝ L≤d):
    ∃B:Rows d n,∀L∈S,∀z∈L,realRows B z=0→z=0:=by
  classical
  induction d generalizing S with
  | zero=>
    refine ⟨0,fun L h z hz _=>?_⟩
    have le:L=⊥:=(Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (r L h)))
    rwa [le] at hz
  | succ d ih=>
    let T:=S.filter (·≠⊥)
    have pick (L:T):∃z∈L.val,z≠0:=by
      by_contra! h;exact (Finset.mem_filter.mp L.property).2 (eq_bot_iff.mpr (fun _ hq=>h _ hq))
    choose z inside nz using pick
    obtain ⟨a,avoid⟩:=one_integral (Finset.univ.image z) (by rintro _ h;obtain ⟨L,_,rfl⟩:=Finset.mem_image.mp h;exact nz L)
    let F:=realRows (fun _:Fin 1=>a)
    let cut:=fun L:Submodule ℝ (WeightCone n)=> L⊓F.ker
    have small (L)(h:L∈S):finrank ℝ (cut L)≤d:=by
      by_cases bot:L=⊥
      · subst L;rw [show cut ⊥=⊥ from bot_inf_eq _];simpa using (Nat.zero_le d)
      have mem:L∈T:=Finset.mem_filter.mpr ⟨h,bot⟩
      let j:T:=⟨L,mem⟩
      have lt:cut L<L:=lt_of_le_of_ne inf_le_left (by
        intro eq;have q:z j∈cut L:=by rw [eq];exact inside j
        have e:F (z j)=0:=q.2
        exact avoid _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) ((realRows_coord _ _ 0).symm.trans (congrFun e 0)))
      exact Nat.le_of_lt_succ (Submodule.finrank_lt_finrank_of_lt lt |>.trans_le (r L h))
    obtain ⟨B,proj⟩:=ih (S.image cut) (by rintro _ mem;obtain ⟨L,h,rfl⟩:=Finset.mem_image.mp mem;exact small L h)
    refine ⟨Fin.cons a B,fun L ht u hu zero=>?_⟩
    have eq(j:Fin (d+1)):wt ((Fin.cons a B : Rows (d+1) n) j) u=0:=(realRows_coord ..).symm.trans (congrFun zero j)
    refine proj _ (Finset.mem_image.mpr ⟨L,ht,rfl⟩) u ⟨hu,?_⟩ ?_
    · funext i;fin_cases i;exact (realRows_coord ..).trans (eq 0)
    funext j;exact (realRows_coord ..).trans (eq j.succ)

theorem trop_frame {W:Set (Point (d+2))} (hd:¬AtLeast W Prod.snd (d+1)):
    ∃B:Rows d (d+2),∀z∈Trop W,realRows B z=0→z=0:=by
  obtain ⟨S,hi,cover⟩:=tropical_flat_cover hd
  let L:=fun A:Rows 2 (d+2)=>(realRows A).ker
  obtain ⟨B,proj⟩:=common_frame d (S.image L) (by rintro _ h;obtain ⟨A,a,rfl⟩:=Finset.mem_image.mp h;exact le_of_eq (ker_dimension A (hi _ a)))
  refine ⟨B,fun z hz eq=>?_⟩
  obtain ⟨A,as,k⟩:=cover z hz
  exact proj _ (Finset.mem_image.mpr ⟨A,as,rfl⟩) z (funext fun i=>(realRows_coord ..).trans (k i)) eq
end EAC.ResultI.StrictCone.Ordinary16
end
