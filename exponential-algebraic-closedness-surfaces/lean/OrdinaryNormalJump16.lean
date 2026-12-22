module
public import OrdinaryClosedPieces16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {d n e:ℕ} {W:Set (Point n)}
abbrev Bilin (n:ℕ):=WeightCone n→ₗ[ℝ](WeightCone n→ₗ[ℝ]ℝ)
def pairForm (l k:Cut n):Bilin n:=l.smulRight k-k.smulRight l
def twoForm (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y x:WeightCone n):Bilin n:=
   ∑j∈L.jets,((a j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*τ (quotientMap L.frame j l₀ l₁ x)) •
      pairForm (l₀.comp (normalMap L.frame j)) (l₁.comp (normalMap L.frame j))
theorem twoForm_val (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y x U V:WeightCone n):
    twoForm L a l₀ l₁ τ X Y x U V=transverse L a l₀ l₁ τ X Y U V x:=by
  simp only [twoForm,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro j hj
  simp only [pairForm,LinearMap.sub_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  change _*blade l₀ l₁ (normalArg L.frame j U) (normalArg L.frame j V)=_
  rw [show blade l₀ l₁ (normalArg L.frame j U) (normalArg L.frame j V)=stripBlade L.frame j l₀ l₁ U V from rfl];ring
theorem twoForm_alt (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y x U:WeightCone n):
    twoForm L a l₀ l₁ τ X Y x U U=0:=by
  simp [twoForm_val,transverse,stripBlade,blade,mul_comm]

def boundaryValue (h:Cut n)(F:Bilin n)(A B C:WeightCone n):ℝ:=
    h A*F B C-h B*F A C+h C*F A B
theorem boundary_of_trace (h:Cut n)(F:Bilin n)(alt:∀u,F u u=0)
    (trace:∀u∈h.ker,∀v∈h.ker,F u v=0)(A B C:WeightCone n):
    boundaryValue h F A B C=0:=by
  by_cases hz:h=0
  · simp [boundaryValue,hz]
  obtain ⟨r,tr⟩:=positive_transverse hz
  let k:=(h (direction r))⁻¹ • direction r
  have one:h k=1:=by simp [k,tr]
  have anti (v:WeightCone n):F v k= -F k v:=by
    have z:=alt (k+v)
    simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at z
    linarith
  have form (u v:WeightCone n):F u v=h u*F k v-h v*F k u:=by
    have ker (t:WeightCone n):t-h t • k∈h.ker:=by change h (_-_)=0;simp [one]
    have z:=trace _ (ker u) _ (ker v)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,alt,mul_zero,sub_zero,anti] at z
    linarith
  unfold boundaryValue;rw [form B C,form A C,form A B];ring

theorem Catalogue.boundary_agrees {L:Layout W d}(D:Catalogue L)(m:Model W e)(ih:Fin d)
    (i:↥D.walls)(v:WeightCone d)(zero:v∈i.val.ker)(other:∀k:↥D.walls,k≠i→k.val v≠0)
    (l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y x:WeightCone n)(wx:realRows L.frame x∈i.val.ker)(A B C:WeightCone n):
    let F:=fun b=>twoForm L (D.mass (switch D.walls i v b)) l₀ l₁ τ X Y x
    boundaryValue (i.val.comp (realRows L.frame)) (F true) A B C =
    boundaryValue (i.val.comp (realRows L.frame)) (F false) A B C:=by
  intro F
  let h:=i.val.comp (realRows L.frame)
  have z:=boundary_of_trace h (F true-F false) (fun u=>by simp [F,twoForm_alt])
    (fun u hu v' hv=>by
      change twoForm _ _ _ _ _ _ _ _ _ _ - twoForm _ _ _ _ _ _ _ _ _ _=0
      simp only [twoForm_val,sub_eq_zero,transverse_eq]
      exact D.face_trace m ih i v zero other l₀ l₁ _ x X Y u v' wx hu hv) A B C
  simp only [boundaryValue,LinearMap.sub_apply] at z ⊢
  simp only [h,LinearMap.comp_apply] at z ⊢;linear_combination z
end EAC.ResultI.StrictCone.Newton16
end
