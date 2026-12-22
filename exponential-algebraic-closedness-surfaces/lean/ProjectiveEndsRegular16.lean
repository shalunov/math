module
public import ProjectiveEndsAllPlaces16
public import WeightedComponentGuard16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open Normal14 Weighted15
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {m:ℕ}
abbrev along:= (Ultrafilter.of (atTop:Filter ℕ):Filter ℕ)
theorem regular_escape (Q:Ideal A)[Q.IsPrime](s:A)(sm:s∈Q)(sn:s≠0)(b:Fin m→A)
    (reg:∀i,∃z:Localization.AtPrime Q,z*algebraMap A _ s=algebraMap A _ (b i)):
    ∃σ:A→ₐ[ℂ]ℂ,σ∈placeVariety Q ∧ ∃ω:ℕ→A→ₐ[ℂ]ℂ, (∀i,ω i s≠0) ∧
      (∀u:A,Tendsto (fun i=>ω i u) along (𝓝 (σ u))) ∧
      ∃v:Vec m,Tendsto (fun i j=>ω i (b j)/ω i s) along (𝓝 v):=by
  let T:=Localization.AtPrime Q
  let f:=algebraMap A T
  have sep:Function.Injective f:=IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors
  choose z read using reg
  choose a c hv using fun i=>IsLocalization.exists_mk'_eq Q.primeCompl (z i)
  have spec (i):z i*f (c i)=f (a i):=hv i ▸ IsLocalization.mk'_spec T (a i) (c i)
  have id (i):b i*(c i:A)=a i*s:=by
    apply sep;rw [map_mul,map_mul,←read,←spec];ring
  let d:A:=∏i,(c i:A)
  have dn:d∉Q:=show d∈Q.primeCompl from Q.primeCompl.prod_mem (fun i _=>(c i).property)
  have live:∃σ:A→ₐ[ℂ]ℂ,σ∈placeVariety Q ∧ σ d≠0:=by
    by_contra! all;apply dn;rw [←placeIdeal_primeVariety Q];exact all
  obtain ⟨σ,mem,nz⟩:=live
  have nz' (j):σ (c j)≠0:=Finset.prod_ne_zero_iff.mp (show (∏j,σ (c j))≠0 by simpa only [d,map_prod] using nz) j (Finset.mem_univ _)
  obtain ⟨ω,ok,lim⟩:=affine_dense σ (s*d) (mul_ne_zero sn (fun e=>dn (e ▸ Q.zero_mem)))
  have alive (i):ω i s≠0:=left_ne_zero_of_mul (by simpa only [map_mul] using ok i)
  have den (i j):ω i (c j)≠0:=Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (show ω i s*(∏k,ω i (c k))≠0 by simpa only [d,map_mul,map_prod] using ok i)) j (Finset.mem_univ _)
  refine ⟨σ,mem,ω,alive,lim,fun j=>σ (a j)/σ (c j),tendsto_pi_nhds.mpr fun j=>?_⟩
  have equal (i):ω i (b j)/ω i s=ω i (a j)/ω i (c j):=(div_eq_div_iff (alive i) (den i j)).mpr
    (by simpa only [map_mul] using congrArg (ω i) (id j))
  exact (lim (a j) |>.div (lim (c j)) (nz' j)).congr (fun i=>(equal i).symm)
end EAC.ResultI.Pivot15.Ends
end
