module
public import OrdinaryDominantFrame16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
variable {n d:ℕ}
theorem positive_one (Z:Finset (WeightCone n)) (nz:∀z∈Z,z≠0):
    ∃a:Row n,(∀i,0<a i) ∧ ∀z∈Z,wt a z≠0:=by
  let R:=fun z:WeightCone n=>{t:ℕ|(curvePoly z).eval (t:ℝ)=0}
  have f (z) (h:z∈Z):(R z).Finite:=
    ((curvePoly z).finite_setOfPred_isRoot (curve_ne (nz z h))).preimage (Nat.cast_injective (R:=ℝ)).injOn
  obtain ⟨t,nt⟩:=((Z.finite_toSet.biUnion (fun z h=>f z h)).insert 0).exists_notMem
  have tp:0<t:=Nat.pos_of_ne_zero (fun e=>nt (Or.inl e))
  exact ⟨moment n t,(fun i=>pow_pos (by exact_mod_cast tp : 0<(t:ℤ)) _),fun z hz e=>nt (Or.inr (mem_iUnion₂.mpr ⟨z,hz,(moment_eval z t).symm.trans e⟩))⟩

/-- A single integral character frame is injective simultaneously on all
planes of a prescribed finite rational fan. Even real, nonrational
planes are allowed as input; the output is an integral torus map. -/
theorem positive_frame (d:ℕ) (S:Finset (Submodule ℝ (WeightCone n))) (r:∀L∈S,finrank ℝ L≤d):
    ∃B:Rows d n,(∀i j,0<B i j) ∧ ∀L∈S,∀z∈L,realRows B z=0→z=0:=by
  classical
  induction d generalizing S with
  | zero=>
    refine ⟨0,fun i=>i.elim0,fun L h z hz _=>?_⟩
    have le:L=⊥:=(Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (r L h)))
    rwa [le] at hz
  | succ d ih=>
    let T:=S.filter (·≠⊥)
    have pick (L:T):∃z∈L.val,z≠0:=by
      by_contra! h;exact (Finset.mem_filter.mp L.property).2 (eq_bot_iff.mpr (fun _ hq=>h _ hq))
    choose z inside nz using pick
    obtain ⟨a,apos,avoid⟩:=positive_one (Finset.univ.image z) (by rintro _ h;obtain ⟨L,_,rfl⟩:=Finset.mem_image.mp h;exact nz L)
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
    obtain ⟨B,bpos,proj⟩:=ih (S.image cut) (by rintro _ mem;obtain ⟨L,h,rfl⟩:=Finset.mem_image.mp mem;exact small L h)
    refine ⟨Fin.cons a B,Fin.cases apos bpos,fun L ht u hu zero=>?_⟩
    have eq(j:Fin (d+1)):wt ((Fin.cons a B : Rows (d+1) n) j) u=0:=(realRows_coord ..).symm.trans (congrFun zero j)
    refine proj _ (Finset.mem_image.mpr ⟨L,ht,rfl⟩) u ⟨hu,?_⟩ ?_
    · funext i;fin_cases i;exact (realRows_coord ..).trans (eq 0)
    funext j;exact (realRows_coord ..).trans (eq j.succ)

theorem positive_dominant_frame {W:Set (Point (d+2))} (hc:ClosedG W) (ir:Irred W)
    (lo:AtLeast W Prod.snd d) (up:¬AtLeast W Prod.snd (d+1)):
    ∃B:Rows d (d+2),(∀i j,0<B i j) ∧ Dominant W (fun p=>monMap B p.2) ∧ ∃C:ℝ,0<C ∧
    (∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖)) ∧ ∀u,(Prod.snd '' fibre W B u).Finite:=by
  obtain ⟨s,dom⟩:=lo
  obtain ⟨A,hi,⟨w,wt⟩,_⟩:=regular_flat_over hc ir s dom up
  obtain ⟨S,hS,cover⟩:=tropical_flat_cover up
  let L:=fun D:Rows 2 (d+2)=>(realRows D).ker
  let T:=insert (L A) (S.image L)
  have rk (K)(h:K∈T):finrank ℝ K≤d:=by
    rcases Finset.mem_insert.mp h with rfl|h
    · exact (ker_dimension A hi).le
    obtain ⟨N,hN,rfl⟩:=Finset.mem_image.mp h;exact (ker_dimension N (hS _ hN)).le
  obtain ⟨B,pos,inj⟩:=positive_frame d T rk
  obtain ⟨z,zt,gen⟩:=projected_open A hi wt B (inj _ (Finset.mem_insert_self ..))
  have ker (x) (xt:x∈Trop W):realRows B x=0→x=0:=by
    obtain ⟨D,sd,h⟩:=cover x xt
    exact inj (L D) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨D,sd,rfl⟩)) x (funext fun i=>(realRows_coord ..).trans (h i))
  obtain ⟨C,cp,bound⟩:=log_proper hc B ker
  exact ⟨B,pos,generic_dominant hc B zt gen,C,cp,bound,fun u=>bounded_toric_points (fibre_closed hc B u) _ (fun p h=>(h.2 ▸ bound p h.1 : ‖logvec p.2‖≤C*(1+‖logvec u‖)))⟩
end EAC.ResultI.StrictCone.Ordinary16
end
