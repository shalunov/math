module
public import TropicalPhysicalFibre15
public import Mathlib.RingTheory.Valuation.LocalSubring
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {k K:Type} [Field k] [Field K] [Algebra k K]

/-- A single valuation dominating the prescribed negative-character
cone simultaneously, and trivial on every nonzero coefficient. -/
theorem cone_dominating_valuation (S:Set K) (mulS:∀x∈S,∀y∈S,x*y∈S)
    (proper:(1:K)∉Submodule.span k S) :
    ∃V:ValuationSubring K,(∀c:k,algebraMap k K c∈V) ∧ S⊆V.nonunits := by
  let A:=Algebra.adjoin k S
  let N:=Submodule.span k S
  have closed (r:A) : ∀x∈N,(r:K)*x∈N := by
    have lift (a:K) (ha:a∈A) : ∀x∈N,a*x∈N := by
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        intro x hx
        induction hx using Submodule.span_induction with
        | mem z hz => exact Submodule.subset_span (mulS a ha _ hz)
        | zero => simp
        | add z v _ _ h g => simpa only [mul_add] using N.add_mem h g
        | smul r a _ h => simpa only [mul_smul_comm] using N.smul_mem r h
      | algebraMap a => intro z hz;simpa only [Algebra.smul_def] using N.smul_mem a hz
      | add a b _ _ h g => intro z hz;simpa only [add_mul] using N.add_mem (h _ hz) (g _ hz)
      | mul a b _ _ h g => intro z hz;simpa only [mul_assoc] using h _ (g _ hz)
    exact lift _ r.2
  let J:Ideal A.toSubring:={
    carrier:={x|(x:K)∈N}
    zero_mem':=N.zero_mem
    add_mem':=fun ha hb=>N.add_mem ha hb
    smul_mem':=fun r _ hy=>closed ⟨r.val,r.2⟩ _ hy}
  have pr:J≠⊤:=fun he=>proper (J.eq_top_iff_one.mp he)
  obtain ⟨V,sub,van⟩:=J.image_subset_nonunits_valuationSubring pr
  exact ⟨V,(fun c=>sub (A.algebraMap_mem c)),fun s hs=>van ⟨⟨s,Algebra.subset_adjoin hs⟩,Submodule.subset_span hs,rfl⟩⟩

/-- Combine a relative negative monomial bank with independent strict
tests on the parameter field. A pure parameter relation cannot cancel the
first level: its difference from 1 is an invertible parameter. -/
theorem cone_refines_parameters (A:IntermediateField k K) (S:Set K) (T:Set A)
    (mulS:∀x∈S,∀y∈S,x*y∈S) (mulT:∀x∈T,∀y∈T,x*y∈T)
    (absorbs:∀x∈S,∀y∈T,x*(y:K)∈S) (first:(1:K)∉Submodule.span A S)
    (second:(1:A)∉Submodule.span k T) :
    ∃V:ValuationSubring K,(∀c:k,algebraMap k K c∈V) ∧ S⊆V.nonunits ∧
      ∀y∈T,(y:K)∈V.nonunits := by
  let U:=S∪A.val '' T
  have closed:∀x∈U,∀y∈U,x*y∈U:=by
    rintro x (hx|⟨a,ha,rfl⟩) y (hy|⟨b,hb,rfl⟩)
    · exact Or.inl (mulS x hx y hy)
    · exact Or.inl (absorbs x hx b hb)
    · apply Or.inl
      change (a:K)*y∈S
      rw [mul_comm];exact absorbs y hy a ha
    · exact Or.inr ⟨a*b,mulT _ ha _ hb,rfl⟩
  let N:=Submodule.span A S
  let M:=Submodule.span k T
  have split {x:K} (hx:x∈Submodule.span k U): ∃y∈N,∃b∈M,x=y+(b:K) := by
    induction hx using Submodule.span_induction with
    | mem v hv =>
      rcases hv with hv|⟨b,hb,rfl⟩
      · exact ⟨v,Submodule.subset_span hv,0,M.zero_mem,(add_zero _).symm⟩
      · exact ⟨0,N.zero_mem,b,Submodule.subset_span hb,(zero_add _).symm⟩
    | zero => exact ⟨0,N.zero_mem,0,M.zero_mem,(zero_add _).symm⟩
    | add a b _ _ h f =>
      obtain ⟨x,hx,c,hc,rfl⟩:=h;obtain ⟨y,hy,d,hd,rfl⟩:=f
      exact ⟨x+y,N.add_mem hx hy,c+d,M.add_mem hc hd,by change _=_+((c:K)+d);ring⟩
    | smul r x _ h =>
      obtain ⟨v,hv,b,hb,rfl⟩:=h
      exact ⟨r • v,N.smul_of_tower_mem r hv,r • b,M.smul_mem r hb,by simp [smul_add]⟩
  have pr:(1:K)∉Submodule.span k U:=by
    intro h
    obtain ⟨y,hy,b,hb,e⟩:=split h
    have ne:1-b≠0:=sub_ne_zero.mpr (fun eq=>second (eq ▸ hb))
    have z:((1-b:A):K)=y:=by change 1-(b:K)=y;linear_combination e
    have hv: (1-b:A)⁻¹ • y∈N:=N.smul_mem _ hy
    apply first
    have eq1:(1-b:A)⁻¹ • y=1:=by
      rw [←z];change ((1-b:A)⁻¹*(1-b):A).val=1
      rw [inv_mul_cancel₀ ne];rfl
    exact eq1 ▸ hv
  obtain ⟨V,cb,uv⟩:=cone_dominating_valuation U closed pr
  exact ⟨V,cb,fun _ hx=>uv (Or.inl hx),fun b hb=>uv (Or.inr ⟨b,hb,rfl⟩)⟩

end EAC.ResultI.StrictCone
end
