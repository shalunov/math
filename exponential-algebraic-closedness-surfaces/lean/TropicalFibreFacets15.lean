module
public import TropicalParameterWeights15
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
namespace EAC.ResultI.StrictCone
open Count.HP.Uniform.SurfaceSigns
variable {n d k s:ℕ}

private def mask (B:Rows s n) (Z:Finset (Fin s)): Rows s n:=fun i=>if i∈Z then B i else 0
private theorem masked_kernel (B:Rows s n) (w:WeightCone n) :
    (realRows (mask B (Finset.univ.filter (fun i=>wt (B i) w=0)))).ker=chamberPlane B w:=by
  ext x
  rw [chamber_mem,LinearMap.mem_ker]
  constructor
  · intro eq i hi
    simpa [realRows_coord,mask,hi] using congrFun eq i
  · intro hh;funext i
    by_cases hi:wt (B i) w = 0
    · simpa [realRows_coord,mask,hi] using hh i hi
    · rw [realRows_coord];simp [mask,hi];simp [wt]

private theorem projection_dimension {F H:Submodule ℝ (WeightCone n)} {P:Rows k n}
    (incl:F≤H) (ker:F≤(realRows P).ker) (onto:Function.Surjective (fun x:H=>realRows P x.val)) :
    finrank ℝ F+k≤finrank ℝ H := by
  let L:=(realRows P).comp H.subtype
  let f:F→ₗ[ℝ]L.ker:=((Submodule.inclusion incl)).codRestrict L.ker (fun x=>ker x.2)
  have inj:Function.Injective f:=by intro x y eq;exact Subtype.ext (congrArg (fun z:L.ker=>(z.val:WeightCone n)) eq)
  have bound:=LinearMap.finrank_le_finrank_of_injective (f:=f) inj
  have dim:=L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from onto)] at dim
  simp at dim;omega

/-- Every full-dimensional open patch of the GENERIC torus fibre lifts to
the kernel of an ACTUAL regular ambient top flat which is surjective over
the parameter block; the intersection of that flat and the fixed-parameter
kernel is exactly the specified relative tangent plane. The rank and
kernel hypotheses only describe the dimension and fixed parameters of
the relative patch. There is no ambient flat or adjacency input. -/
theorem lift_relative_facet {V W:Set (Point (d+2))} {R} (fib:FiberModel V R W)
    {K:Type} [Field K] [Algebra ℂ K] {q:(Point (d+2)→ℂ)→ₐ[ℂ]K} (hq:Generic W q)
    (P:Rows k (d+2)) (pi:Indep P) (dom:Dominant W (fun p=>monMap P p.2))
    (A:IntermediateField ℂ K) (inc:∀i,(genericCharacter fib.closed hq).val (P i)∈A)
    (F:Submodule ℝ (WeightCone (d+2))) (fr:finrank ℝ F+k=d) (fix:F≤(realRows P).ker)
    (U:Set F) (op:IsOpen U) (non:U.Nonempty)
    (rel:∀x∈U,(x:WeightCone (d+2))∈TropAt A (genericCharacter fib.closed hq)):
    ∃D:Rows 2 (d+2), Indep D ∧ (RegularFlat W D).Nonempty ∧
      Function.Surjective (fun z:(realRows D).ker=>realRows P z.val) ∧
      (realRows D).ker ⊓ (realRows P).ker=F := by
  classical
  obtain ⟨s,B,cell⟩:=actual_trop_fan fib.closed fib.irred
  let lin (i:Fin s):WeightCone (d+2)→ₗ[ℝ]ℝ:=(LinearMap.proj 0).comp (realRows (fun _:Fin 1=>B i))
  have applyL (i) (x):lin i x=wt (B i) x:=realRows_coord _ _ _
  let I:={i:Fin s // ¬ F≤(lin i).ker}
  let cut (i:I):=((lin i.val).ker).comap F.subtype
  have dense (i:I):Dense ((cut i:Set F)ᶜ):=by
    rw [←interior_eq_empty_iff_dense_compl]
    refine not_nonempty_iff_eq_empty.mp fun h=>i.2 ?_
    have full:cut i=⊤:=(cut i).eq_top_of_nonempty_interior' h
    intro x hx;exact (show (⟨x,hx⟩:F)∈cut i from full ▸ Submodule.mem_top)
  obtain ⟨u,hu,avoid⟩:=(dense_iInter_of_isOpen (fun i=>(cut i).closed_of_finiteDimensional.isOpen_compl) dense).inter_open_nonempty U op non
  have ni (i:I):wt (B i.val) u.val≠0:=fun eq=>mem_iInter.mp avoid i (show u∈cut i from (applyL ..).trans eq)
  obtain ⟨v,hv,gen⟩:=character_generic_weight fib.closed fib.irred (by simpa using fib.codim.1) (by simpa using fib.codim.2) P pi dom
  let J:={Z:Finset (Fin s) // ¬Function.Surjective (fun x:(realRows (mask B Z)).ker=>realRows P x.val)}
  choose b bn kill using fun j:J=>projected_kernel_wall P (mask B j.val) j.2
  let c (j:J):=rowCompose (b j) P
  have cn (j:J):wt (c j) v≠0:=by dsimp only [c];rw [rowCompose_wt];exact gen _ (bn j)
  obtain ⟨w,hw,h1,h2⟩:=relative_open_cone_lift fib.closed hq A u.val v (rel u hu) hv
    (fun i:I=>negativeRow (B i.val) u.val) (fun j:J=>negativeRow (c j) v)
    (fun i=>wt_negativeRow _ _ (ni i)) (fun j=>wt_negativeRow _ _ (cn j))
    (fun j=>negativeRow_mem _ _ _ _ (rowCompose_mem fib.closed hq P A inc (b j)))
  let H:=chamberPlane B w
  have embed:F≤H:=by
    intro x hx;apply chamber_mem.mpr;intro i eq
    by_cases yes:F≤(lin i).ker
    · exact (applyL ..).symm.trans (yes hx)
    · exact (nonzero_of_negativeRow (h1 ⟨i,yes⟩) eq).elim
  have onto:Function.Surjective (fun x:H=>realRows P x.val):=by
    let Z:=Finset.univ.filter fun i=>wt (B i) w=0
    have equal:(realRows (mask B Z)).ker=H:=masked_kernel B w
    by_contra bad
    have no:¬Function.Surjective (fun x:(realRows (mask B Z)).ker=>realRows P x.val):=by rwa [equal]
    let j:J:=⟨Z,no⟩
    have wm:w∈(realRows (mask B Z)).ker:=equal ▸ (chamber_mem.mpr (fun _ h=>h))
    exact (nonzero_of_negativeRow (h2 j)) ((rowCompose_wt _ _ _).trans (kill j w wm))
  have upper:¬AtLeast W Prod.snd (d+1):=by simpa using fib.codim.2
  obtain ⟨cap,exist⟩:=chamber_top upper B w hw (fun x eq=>(cell w x eq).mp hw)
  have lower:=projection_dimension embed fix onto
  obtain ⟨D,di,reg,eq⟩:=exist (fr.ge.trans lower)
  refine ⟨D,di,reg,?_,?_⟩
  · rwa [eq]
  · rw [eq]
    let G:=H⊓(realRows P).ker
    have gg:G≤(realRows P).ker:=inf_le_right
    have high:=projection_dimension (show G≤H from inf_le_left) gg onto
    have capH:finrank ℝ H≤d:=cap
    exact (Submodule.eq_of_le_of_finrank_le (show F≤G from le_inf embed fix) (by omega)).symm

end EAC.ResultI.StrictCone
end
