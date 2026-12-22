module
public import OrdinaryBranchWeights16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16
variable {n d:ℕ} {W:Set (Point n)}
abbrev Cut (d:ℕ):=WeightCone d→ₗ[ℝ]ℝ
def probeMap (a:Fin n→ℕ):Cut n:=∑i,(a i:ℝ) • (LinearMap.proj i : (Fin n→ℝ)→ₗ[ℝ]ℝ)
theorem probeMap_val (a:Fin n→ℕ)(v):probeMap a v=probe a v:=by simp [probeMap,probe,wt,LinearMap.sum_apply]
def test0 (a:Fin n→ℕ) (f:Branch d n):Cut d:=(probeMap a).comp f
def regular (H:Finset (Cut d)) (v:WeightCone d):Prop:=∀f∈H,f v≠0
def together (H:Finset (Cut d)) (v w:WeightCone d):Prop:=∀f∈H,f v≤0↔f w≤0

/-- A finite *homogeneous* real hyperplane arrangement on which every
actual tropical branch has constant integral physical multiplicity.
Zero multiplicity encodes inactive candidate branches. -/
theorem mass_arrangement (L:Layout W d):
    ∃H:Finset (Cut d),0∉H ∧
      (∀v,regular H v→Set.InjOn (fun f:Branch d n=>f v) L.jets) ∧
      ∀v w,regular H v→ regular H w→together H v w→∀U V,Matching L.h v U→Matching L.h w V→
        ∀f∈L.jets,hits U (f v)=hits V (f w):=by
  obtain ⟨a,identify⟩:=positive_probe (F:=L.jets)
  let P:=observant L.h a
  let edges:=((L.jets×ˢL.jets).image (fun fg=>test0 a fg.1-test0 a fg.2))
  let facets:=fun f:Branch d n=>(Finset.univ : Finset (Sites P × Sites P)).image (fun ij=>term P (test0 a f) ij.1-term P (test0 a f) ij.2)
  let R:=edges∪(L.jets.biUnion facets)
  let H:=R.erase 0
  have cutreg {v:WeightCone d} (hv:regular H v) {f g:Branch d n}(fF:f∈L.jets)(gF:g∈L.jets):
      probe a (f v)=probe a (g v)→f=g:=by
    intro equal;apply identify fF gF;funext y
    by_contra ne
    let D:=test0 a f-test0 a g
    have nz:D≠0:=by
      intro zero;apply ne;have z:=LinearMap.congr_fun zero y
      simpa only [D,LinearMap.sub_apply,test0,LinearMap.comp_apply,probeMap_val,LinearMap.zero_apply,sub_eq_zero] using z
    have mem:D∈H:=Finset.mem_erase.mpr ⟨nz,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(f,g),Finset.mem_product.mpr ⟨fF,gF⟩,rfl⟩)⟩
    exact hv _ mem (by change test0 a f v-test0 a g v=0;simpa only [test0,LinearMap.comp_apply,probeMap_val] using sub_eq_zero.mpr equal)
  refine ⟨H,by simp [H],fun v hv f ff g gf e=>cutreg hv ff gf (congrArg (probe a) e),?_⟩
  intro v w rv rw same U V hu hv f ff
  have order (i j:Sites P):term P (test0 a f) i v≤term P (test0 a f) j v↔term P (test0 a f) i w≤term P (test0 a f) j w:=by
    let D:=term P (test0 a f) i-term P (test0 a f) j
    by_cases dz:D=0
    · have q (y:WeightCone d):term P (test0 a f) i y=term P (test0 a f) j y:=sub_eq_zero.mp (LinearMap.congr_fun dz y)
      simp only [q v,q w,le_refl]
    have mem:D∈H:=Finset.mem_erase.mpr ⟨dz,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,ff,Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩)⟩
    simpa only [D,LinearMap.sub_apply,sub_nonpos] using same D mem
  have mark:=scalar_chamber_counts L.h a (test0 a f) v w (probe a ∘ U) (probe a ∘ V) (hu.1 a) (hv.1 a) order
  have revert (x:WeightCone d)(hx:regular H x) (J:Fin L.h.m.natDegree→WeightCone n) (jm:Matching L.h x J):
      hits (probe a ∘ J) (test0 a f x)=hits J (f x):=by
    unfold hits;congr 1
    ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,test0,LinearMap.comp_apply,probeMap_val]
    refine ⟨fun e=>?_,fun e=>congrArg (probe a) e⟩
    obtain ⟨g,gf,gi⟩:=L.covers (J i) (jm.2 i).1
    rw [(jm.2 i).2] at gi
    rw [←gi];exact congrArg (fun a:Branch d n=>a x) (cutreg hx gf ff ((congrArg (probe a) gi).trans e))
  rw [revert v rv U hu,revert w rw V hv] at mark;exact mark

end EAC.ResultI.StrictCone.Newton16
end
