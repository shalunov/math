module
public import OrdinaryFaceTraces16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d n:ℕ} {W:Set (Point n)}
def normalMap (B:Rows d n)(j:Branch d n):Branch n n:=LinearMap.id-j.comp (realRows B)
def quotientMap (B:Rows d n)(j:Branch d n)(l₀ l₁:Cut n):WeightCone n→L[ℝ]ℝ×ℝ:=
   ((l₀.prod l₁).comp (normalMap B j)).toContinuousLinearMap
theorem quotientMap_apply (B:Rows d n)(j:Branch d n)(l₀ l₁:Cut n)(x:WeightCone n):
    quotientMap B j l₀ l₁ x=(l₀ (normalArg B j x),l₁ (normalArg B j x)):=rfl
def detPair (p q:ℝ×ℝ):ℝ:=p.1*q.2-p.2*q.1
theorem stripBlade_eq (B:Rows d n)(j:Branch d n)(l₀ l₁:Cut n)(U V:WeightCone n):
    stripBlade B j l₀ l₁ U V=detPair (quotientMap B j l₀ l₁ U) (quotientMap B j l₀ l₁ V):=rfl
theorem normal_curl (k:(ℝ×ℝ)→L[ℝ]ℝ) (p q r:ℝ×ℝ):
    k p*detPair q r-k q*detPair p r+k r*detPair p q=0:=by
  have read (w:ℝ×ℝ):k w=w.1*k (1,0)+w.2*k (0,1):=by
    calc
      k w = k (w.1 • ((1,0):ℝ×ℝ)+w.2 • (0,1)) := congrArg k (by ext <;> simp)
      _ = _ := by rw [map_add,map_smul,map_smul];rfl
  rw [read p,read q,read r];unfold detPair;ring

/-- Transverse regularization of one signed chamber's actual positive weight,
by an arbitrary differentiable density in the two normal variables. -/
def transverse (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y U V x:WeightCone n):ℝ:=
  ∑j∈L.jets,((a j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*stripBlade L.frame j l₀ l₁ U V)*
     τ (quotientMap L.frame j l₀ l₁ x)

theorem transverse_eq (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y U V x:WeightCone n):
    transverse L a l₀ l₁ τ X Y U V x=softPiece L a l₀ l₁ (fun z=>τ (l₀ z,l₁ z)) x X Y U V:=by
  apply Finset.sum_congr rfl;intro j hj;rw [quotientMap_apply];ring

theorem transverse_deriv (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)
    (X Y U V x D:WeightCone n):
    fderiv ℝ (transverse L a l₀ l₁ τ X Y U V) x D=
      ∑j∈L.jets,((a j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*stripBlade L.frame j l₀ l₁ U V)*
       fderiv ℝ τ (quotientMap L.frame j l₀ l₁ x) (quotientMap L.frame j l₀ l₁ D):=by
  let Q:=fun j=>quotientMap L.frame j l₀ l₁
  let c:=fun j=>(a j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*stripBlade L.frame j l₀ l₁ U V
  have h (j:Branch d n):HasFDerivAt (fun y=>c j*τ (Q j y)) (c j • (fderiv ℝ τ (Q j x)).comp (Q j)) x:=
    ((sf (Q j x)).hasFDerivAt.comp x (Q j).hasFDerivAt).const_mul (c j)
  have s:=HasFDerivAt.fun_sum (u:=L.jets) (fun j _=>h j)
  exact congrArg (fun T:WeightCone n→L[ℝ]ℝ=>T D) s.fderiv |>.trans (by simp [Q,c,smul_eq_mul])

theorem transverse_closed (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)
    (X Y U V T x:WeightCone n):
    fderiv ℝ (transverse L a l₀ l₁ τ X Y V T) x U-
    fderiv ℝ (transverse L a l₀ l₁ τ X Y U T) x V+
    fderiv ℝ (transverse L a l₀ l₁ τ X Y U V) x T=0:=by
  simp only [transverse_deriv L a l₀ l₁ τ sf,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro j hj
  let Q:=quotientMap L.frame j l₀ l₁
  let k:=fderiv ℝ τ (Q x)
  have eq:=normal_curl k (Q U) (Q V) (Q T)
  simp only [stripBlade_eq]
  linear_combination (a j:ℝ)*detPair (Q X) (Q Y)*eq
end EAC.ResultI.StrictCone.Newton16
end
