module
public import StrictFrozenGraphRecords15
public import ProjectivePeakDegree15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix MvPolynomial
namespace EAC.ResultI.StrictCone.Freeze15
open Return14 Hol
variable {n d h:ℕ} {V:Set (Point n)} {J:Type} [Fintype J]
def rowPolynomial (r:Row n):MvPolynomial (Fin n) ℂ:=∑j,C (r j:ℂ)*X j
theorem eval_row (r:Row n) (x:Vec n):eval x (rowPolynomial r)=lin r x:=by simp [rowPolynomial,lin]
theorem linear_row_free (fr:Free V) (H:Rows h n) (rank:Indep H):
    ∀r:Row h,r≠0→∀c:ℂ,∃x∈addClosure V,(∑i,r i • eval x (rowPolynomial (H i)))≠c:=by
  classical
  intro r nr c
  let R:Rows 1 h:=fun _=>r
  let b:Row n:=(R*H) 0
  have combine (x:Vec n):lin b x=lin r (addMap H x):=congrFun (add_comp R H x) 0
  have non:b≠0:=by
    intro bz;apply nr;ext j
    obtain ⟨x,e⟩:=rank (Pi.single j 1)
    have k:=combine x
    rw [bz,e] at k;simp [lin,Pi.single_apply,Finset.sum_ite_eq',mul_ite] at k
    change r j=0;exact_mod_cast k.symm
  obtain ⟨a,mem,ne⟩:=(fr b non c).1
  refine ⟨a.1,fun f hf van=>van a mem,?_⟩
  rw [combine] at ne;simpa only [eval_row,zsmul_eq_mul,lin,addMap] using ne

/-- Construction of the row-polynomial and variety inputs to O1 from
the original V. In particular, no freeness or irreducibility of a
new enlargement is supplied. -/
theorem freeze_surface_rows (surf:Surface V) (H:Rows h n) (rank:Indep H)
    (B:Set (Vec (n+h))) (factor:∀u∈B,firstBlock u∈addClosure V)
    (τ:Vec 3→CoordRing B→ₐ[ℂ]ℂ) (v:Fin 2→ℝ)
    (X:Vec 3→Vec n) (U:Fin h→Vec 3→ℂ)
    (pole:∀i,FinitePole (fun z=>X z i) (center v)) (an:∀i,AnalyticAt ℂ (U i) (center v))
    (physical:∀ᶠ z in 𝓝 (center v),z 0≠0→
      baseSlot B (τ z)=Fin.append (X z) (fun j=>Complex.exp (U j z)) ∧ ∀j,U j z=lin (H j) (X z))
    (chart:∃ᶠ t in 𝓝[≠](0:ℂ),
      (∀i,AnalyticAt ℂ (fun b=>X (slice t b) i) (imagCenter v)) ∧
      (∀ᶠ b in 𝓝 (imagCenter v),X (slice t b)∈addClosure V) ∧
      ∃q:Fin 2→MvPolynomial (Fin n) ℂ,∀i,(fun b=>eval (X (slice t b)) (q i))=ᶠ[𝓝 (imagCenter v)](fun b=>b i))
    (A Q:J→CoordRing B) (nq:∀j,Q j≠0) (c:CoordRing B) (nc:c≠0):
    ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 v,∀ᶠ x in 𝓝 (center b),CoefficientsOn τ A Q c x k u:=by
  apply freeze_graph_records (addClosure V) (Pivot15.additive_prime surf.1.2.1) (Pivot15.additive_upper surf.2.2.2)
    B factor τ v (fun i=>rowPolynomial (H i)) (linear_row_free surf.1.2.2.1 H rank) X U pole an _ chart A Q nq c nc
  simpa only [eval_row] using physical

end EAC.ResultI.StrictCone.Freeze15
end
