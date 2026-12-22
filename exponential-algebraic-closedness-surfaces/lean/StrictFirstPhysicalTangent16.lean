module
public import StrictFirstPhysicalLine16
public import StrictFirstLineDisplays16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows Spread
variable {n:ℕ}{V:Set (Point n)}
def tangent (c:ℂ):Vec 3:=![0,-c,1]
abbrev pencilField {K:Type}[Field K][Algebra ℂ K](v:Fin 3→K)(c:ℂ):=
  algebraicClosure (IntermediateField.adjoin (IntermediateField.adjoin ℂ {v 0}) {v 1+algebraMap ℂ K c*v 2}) K
theorem field_tangent {K:Type}[Field K][Algebra ℂ K](v:Fin 3→K)(c:ℂ)(δ:Derivation (pencilField v c) K K)(unit:δ (v 2)=1):
    (∀a:ℂ,δ (algebraMap ℂ K a)=0) ∧∀i,δ (v i)=algebraMap ℂ K (tangent c i):=by
  let T:=IntermediateField.adjoin ℂ {v 0}
  let z:=v 1+algebraMap ℂ K c*v 2
  let U:=IntermediateField.adjoin T {z}
  let F:=pencilField v c
  have scalar(a:T):δ (algebraMap T K a)=0:=by
    rw [IsScalarTower.algebraMap_apply T U K,IsScalarTower.algebraMap_apply U F K];exact δ.map_algebraMap _
  have co(a:ℂ):δ (algebraMap ℂ K a)=0:=by
    exact (congrArg δ (IsScalarTower.algebraMap_apply ℂ T K a)).trans (scalar _)
  have zs:δ z=0:=by
    let v:U:=⟨z,IntermediateField.subset_adjoin T _ (mem_singleton _)⟩
    change δ (algebraMap U K v)=0
    rw [IsScalarTower.algebraMap_apply U F K];exact δ.map_algebraMap _
  refine ⟨co,?_⟩;intro i;fin_cases i
  · change δ (v 0)=algebraMap ℂ K 0;rw [map_zero]
    exact scalar ⟨v 0,IntermediateField.subset_adjoin ℂ _ (mem_singleton _)⟩
  · change δ (v 1)=algebraMap ℂ K (-c)
    change δ (v 1+algebraMap ℂ K c*v 2)=0 at zs
    rw [map_add,Derivation.leibniz,co,unit] at zs;simp only [smul_eq_mul,mul_zero,mul_one,add_zero] at zs
    simpa only [map_neg] using eq_neg_of_add_eq_zero_left zs
  · change δ (v 2)=algebraMap ℂ K 1;simpa only [map_one] using unit
theorem PlaneArc.axis {w:WeightedContact V}{c:ℂ}{z:Vec 3}(p:PlaneArc w c z)(i:Fin 3):
    Mero.D (arcHom p.η p.hol (paramPoly w (addClosure V) i))=algebraMap ℂ Mero.M (tangent c i):=by
  apply Subtype.ext;apply Mero.eq_germ.mpr
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  have e:(fun s=>p.η s (paramPoly w (addClosure V) i))=ᶠ[𝓝 (0:ℂ)] (fun s=>line c z s i):=p.read.mono fun s h=>h i
  filter_upwards [e.deriv] with s d
  change deriv (fun s=>p.η s (paramPoly w (addClosure V) i)) s=tangent c i
  rw [d];fin_cases i
  · exact deriv_const ..
  · have h:=((hasDerivAt_const (x:=s) (z 1)).sub ((hasDerivAt_const (x:=s) c).mul (hasDerivAt_id s))).deriv
    simpa [line,tangent] using h
  · have h:=((hasDerivAt_const (x:=s) (z 2)).add (hasDerivAt_id s)).deriv
    simpa [line,tangent] using h
end EAC.ResultI.Weighted15.Leaf16.First
end

