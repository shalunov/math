module
public import StrictAffineReturn15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {N q m:ℕ}
def evaluateRows (v:HExp q N m) : Vec m →ₗ[ℂ] (HBlocks q N → ℂ) where
  toFun c:=HEval v c
  map_add' x y:=by ext H; simp [HEval,add_mul,Finset.sum_add_distrib]
  map_smul' x y:=by ext H; exact heval_multiple v y x H

/-- One genuine compact slice of all nonzero projective polynomials of a finite monomial
bank. We divide out identities first, so the statement holds even with duplicate monomials;
no nondegenerate coordinate-limit hypothesis is needed later. -/
theorem record_slice (v:HExp q N m) : ∃S:Set (Vec m),IsCompact S ∧ (∀s∈S,∃H,HEval v s H≠0) ∧
    ∀c:Vec m,(∃H,HEval v c H≠0)→∃s∈S,∃k:ℂ,k≠0∧∀H,HEval v s H=k*HEval v c H := by
  let L:=evaluateRows v
  obtain ⟨T,hT⟩:=Submodule.exists_isCompl (LinearMap.ker L)
  let S: Set (Vec m):=sphere 0 1 ∩ T
  refine ⟨S,(isCompact_sphere _ _).inter_right T.closed_of_finiteDimensional,?_,?_⟩
  · intro s hs
    by_contra! all
    have ks:s∈LinearMap.ker L:=by ext H;exact all H
    have zero:=Submodule.disjoint_def.mp hT.disjoint s ks hs.2
    have sz:=hs.1
    simp [zero] at sz
  · intro c live
    have hc:c∈LinearMap.ker L⊔T:=by rw [hT.sup_eq_top];trivial
    obtain ⟨y,hy,z,hz,eq⟩:=Submodule.mem_sup.mp hc
    have same:L c=L z:=by rw [←eq,map_add,LinearMap.mem_ker.mp hy,zero_add]
    have nz:z≠0:=by
      intro dead
      obtain ⟨H,h⟩:=live
      apply h
      change L c H=0
      simpa only [dead,map_zero,Pi.zero_apply] using congrFun same H
    let k:ℂ:=(‖z‖:ℂ)⁻¹
    have nk:k≠0:=inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))
    refine ⟨k • z,⟨?_,T.smul_mem k hz⟩,k,nk,fun H=>?_⟩
    · simp [k,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
    · rw [heval_multiple];exact congrArg (k*·) (congrFun same H).symm

/-- Simultaneous actual projective limits of any finite list of variable-dimensional
records. A common subsequence works; no analytic, definable or flat-family hypothesis. -/
theorem simultaneous_records {ι:Type} [Fintype ι] (q m:ι→ℕ) (v:∀i,HExp (q i) N (m i))
    (C:∀i,ℕ→Vec (m i)) (nz:∀i j,∃H,HEval (v i) (C i j) H≠0) :
    ∃b:ℕ→ℕ,StrictMono b ∧∀i,∃s:Vec (m i), (∃H,HEval (v i) s H≠0) ∧
      ∃a:ℕ→Vec (m i),Tendsto a atTop (𝓝 s) ∧ ∀j,∃k:ℂ,k≠0∧∀H,HEval (v i) (a j) H=k*HEval (v i) (C i (b j)) H := by
  choose S cp nons rep using fun i=>record_slice (v i)
  choose c mem k kn eq using fun i j=>rep i (C i j) (nz i j)
  obtain ⟨s,hs,b,mono,lim⟩:=
    (isCompact_univ_pi cp).tendsto_subseq (x:=fun j i=>c i j) (fun j=>Set.mem_univ_pi.mpr (fun i=>mem i j))
  refine ⟨b,mono,fun i=>⟨s i,nons i _ ((Set.mem_univ_pi.mp hs) i),fun j=>c i (b j),tendsto_pi_nhds.mp lim i,?_⟩⟩
  exact fun j=>⟨k i (b j),kn i (b j),eq i (b j)⟩
end EAC.ResultI.Return14
end
