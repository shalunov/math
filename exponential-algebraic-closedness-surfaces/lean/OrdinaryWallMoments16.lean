module
public import OrdinaryFlatCoverage16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {n d:ℕ} {W:Set (Point n)}
def cluster (J:Finset (Branch d n))(o:WeightCone d)(p:WeightCone n):Finset (Branch d n):=J.filter (fun j=>j o=p)

theorem flux_cluster (J:Finset (Branch d n))(c:Branch d n→ℕ)(o u:WeightCone d)(p:WeightCone n):
    vectorFlux J c o u p=∑j∈cluster J o p,(c j:ℝ) • j u:=by
  simp [vectorFlux,cluster,Finset.sum_filter]
theorem flux_mass (L:Layout W d)(a b:Branch d n→ℕ)(o u:WeightCone d)(p:WeightCone n)(un:u≠0)
    (bal:vectorFlux L.jets a o u p=vectorFlux L.jets b o u p):
    (∑j∈cluster L.jets o p,(a j:ℝ))=(∑j∈cluster L.jets o p,(b j:ℝ)):=by
  simp only [flux_cluster] at bal
  have read (c:Branch d n→ℕ): realRows L.frame (∑j∈cluster L.jets o p,(c j:ℝ) • j u) =
      (∑j∈cluster L.jets o p,(c j:ℝ)) • u:=by
    rw [map_sum,Finset.sum_smul];apply Finset.sum_congr rfl;intro j hj
    rw [map_smul,L.onto j (Finset.mem_filter.mp hj).1]
  have eq:=congrArg (realRows L.frame) bal
  rw [read,read] at eq
  rw [←sub_eq_zero,←sub_smul,smul_eq_zero] at eq
  exact sub_eq_zero.mp (eq.resolve_right un)

theorem flux_affine (L:Layout W d)(a b:Branch d n→ℕ)(o u:WeightCone d)(p:WeightCone n)(un:u≠0)
    (bal:vectorFlux L.jets a o u p=vectorFlux L.jets b o u p)(A:ℝ)(h:Cut n):
    (∑j∈cluster L.jets o p,(a j:ℝ)*(A+h (j u)))=(∑j∈cluster L.jets o p,(b j:ℝ)*(A+h (j u))):=by
  have read (c:Branch d n→ℕ):
      (∑j∈cluster L.jets o p,(c j:ℝ)*(A+h (j u)))=(∑j∈cluster L.jets o p,(c j:ℝ))*A+h (vectorFlux L.jets c o u p):=by
    simp [mul_add,Finset.sum_add_distrib,Finset.sum_mul,flux_cluster,map_sum,smul_eq_mul]
  rw [read,read,bal,flux_mass L a b o u p un bal]

def blade (l₀ l₁:Cut n)(X Y:WeightCone n):ℝ:=l₀ X*l₁ Y-l₁ X*l₀ Y
theorem blade_rankOne (l₀ l₁:Cut n)(X Y:WeightCone n)(s t:ℝ):
    ∃A:ℝ,∃h:Cut n,∀z,blade l₀ l₁ (X-s • z) (Y-t • z)=A+h z:=by
  refine ⟨blade l₀ l₁ X Y,(-s*l₁ Y+t*l₁ X) • l₀+(s*l₀ Y-t*l₀ X) • l₁,?_⟩
  intro z;simp [blade,smul_eq_mul];ring

def stripBlade (B:Rows d n)(j:Branch d n)(l₀ l₁:Cut n)(X Y:WeightCone n):ℝ:=
   blade l₀ l₁ (X-j (realRows B X)) (Y-j (realRows B Y))

/-- The weighted real 2-normal alternating forms match across each entire
facet. This is the coefficient cancellation needed for the closed ordinary
fan current; the scalar count alone would not suffice. -/
theorem flux_blade (L:Layout W d)(a b:Branch d n→ℕ)(o u:WeightCone d)(p:WeightCone n)(f:Cut d)
    (tr:f u≠0)(bal:vectorFlux L.jets a o u p=vectorFlux L.jets b o u p)
    (same:∀j∈cluster L.jets o p,∀k∈cluster L.jets o p,∀z∈f.ker,j z=k z)
    (l₀ l₁:Cut n)(X Y:WeightCone n):
    (∑j∈cluster L.jets o p,(a j:ℝ)*stripBlade L.frame j l₀ l₁ X Y) =
      ∑j∈cluster L.jets o p,(b j:ℝ)*stripBlade L.frame j l₀ l₁ X Y:=by
  by_cases emp:(cluster L.jets o p).Nonempty
  · obtain ⟨k,hk⟩:=emp
    let s:=fun Z:WeightCone n=>f (realRows L.frame Z)/f u
    let base:=fun Z:WeightCone n=>realRows L.frame Z-s Z • u
    have inK (Z):base Z∈f.ker:=by change f (base Z)=0;simp [base,s,tr]
    have eq (j)(hj:j∈cluster L.jets o p)(Z:WeightCone n):
        Z-j (realRows L.frame Z)=(Z-k (base Z))-s Z • j u:=by
      rw [←same j hj k hk _ (inK Z)];simp [base];abel
    obtain ⟨A,h,coef⟩:=blade_rankOne l₀ l₁ (X-k (base X)) (Y-k (base Y)) (s X) (s Y)
    have read (c:Branch d n→ℕ):
        (∑j∈cluster L.jets o p,(c j:ℝ)*stripBlade L.frame j l₀ l₁ X Y) =
        ∑j∈cluster L.jets o p,(c j:ℝ)*(A+h (j u)):=by
      apply Finset.sum_congr rfl;intro j hj;rw [stripBlade,eq j hj X,eq j hj Y,coef]
    rw [read,read];exact flux_affine L a b o u p (fun e=>tr (e ▸ map_zero f)) bal A h
  simp [Finset.not_nonempty_iff_eq_empty.mp emp]
end EAC.ResultI.StrictCone.Newton16
end
