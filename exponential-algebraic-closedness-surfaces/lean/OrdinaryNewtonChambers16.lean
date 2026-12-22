module
public import OrdinaryCrossWall16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14
variable {d:ℕ}
abbrev Sites (P:Polynomial (BP d)):=Σj:↥P.support,↥(P.coeff j.val).support
def linearRate (a:Fin d→₀ℕ):WeightCone d→ₗ[ℝ]ℝ:=∑i,(a i:ℝ) • (LinearMap.proj i : (Fin d→ℝ)→ₗ[ℝ]ℝ)
theorem linearRate_apply (a:Fin d→₀ℕ) (v:WeightCone d):linearRate a v=rate a v:=by simp [linearRate,rate,wt,LinearMap.sum_apply]
def site (P:Polynomial (BP d)) (k:Sites P) (v:WeightCone d) (s:ℝ):ℝ:=rate k.2.val v+(k.1.val:ℝ)*s
theorem site_le {P:Polynomial (BP d)} (pn:P≠0) (k:Sites P)(v:WeightCone d)(s:ℝ):site P k v s≤newtonHeight P pn v s:=by
  have hn:=Polynomial.mem_support_iff.mp k.1.2
  unfold newtonHeight
  apply Finset.le_sup'_of_le _ k.1.2
  rw [dif_pos hn];exact add_le_add_left (Finset.le_sup' (fun α=>rate α v) k.2.2) _
theorem site_attains {P:Polynomial (BP d)} (pn:P≠0) (v:WeightCone d)(s:ℝ):∃k:Sites P,site P k v s=newtonHeight P pn v s:=by
  let F:=fun i:ℕ=>(if h:P.coeff i≠0 then maxRate (P.coeff i) v h else 0)+(i:ℝ)*s
  obtain ⟨j,hj,top⟩:=Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr pn) F
  have hn:=Polynomial.mem_support_iff.mp hj
  obtain ⟨a,ha,mark⟩:=Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hn) (fun a=>rate a v)
  refine ⟨⟨⟨j,hj⟩,⟨a,ha⟩⟩,?_⟩
  change rate a v+(j:ℝ)*s=newtonHeight P pn v s
  rw [show newtonHeight P pn v s=F j from top];simp only [F,dif_pos hn]; rw [←mark];rfl
def term (P:Polynomial (BP d)) (T:WeightCone d→ₗ[ℝ]ℝ) (k:Sites P):WeightCone d→ₗ[ℝ]ℝ:=
  linearRate k.2.val+(k.1.val:ℝ) • T
theorem term_at (P:Polynomial (BP d)) (T:WeightCone d→ₗ[ℝ]ℝ) (k:Sites P)(v:WeightCone d):term P T k v=site P k v (T v):=by simp [term,site,linearRate_apply]
/-- Across one fixed ordering of the finitely many homogeneous terms, the
same Newton face, including ties and their integer right slopes, is active. -/
theorem common_face (P:Polynomial (BP d)) (pn:P≠0) (T:WeightCone d→ₗ[ℝ]ℝ) (v w:WeightCone d)
    (eq:∀i j:Sites P,term P T i v≤term P T j v ↔ term P T i w≤term P T j w):
    ∃k:Sites P,∀x∈({v,w}:Set (WeightCone d)),∀ᶠh:ℝ in 𝓝[>] 0,
      newtonHeight P pn x (T x+h)-newtonHeight P pn x (T x)=(k.1.val:ℝ)*h:=by
  let good:Finset (Sites P):=Finset.univ.filter (fun k=>site P k v (T v)=newtonHeight P pn v (T v))
  have ne:good.Nonempty:=by obtain ⟨k,hit⟩:=site_attains pn v (T v);exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
  obtain ⟨k,km,maximal⟩:=Finset.exists_max_image good (fun k=>k.1.val) ne
  have bestv:∀i:Sites P,site P i v (T v)≤site P k v (T v):=fun i=>(site_le pn i v _).trans_eq (Finset.mem_filter.mp km).2.symm
  refine ⟨k,fun x hx=>?_⟩
  have same (i j:Sites P):site P i v (T v)≤site P j v (T v)↔site P i x (T x)≤site P j x (T x):=by
    rcases hx with h|h
    · subst x;exact Iff.rfl
    have xw:x=w:=h;subst x;simpa only [term_at] using eq i j
  have best (i:Sites P):site P i x (T x)≤site P k x (T x):=(same i k).mp (bestv i)
  have g (i:Sites P):∀ᶠh:ℝ in 𝓝[>] 0,site P i x (T x+h)≤site P k x (T x+h):=by
    rcases (best i).lt_or_eq with hi|hi
    · have f (j:Sites P):Continuous (fun h:ℝ=>site P j x (T x+h)):=by unfold site;fun_prop
      exact ((f i).continuousWithinAt.tendsto.eventually_lt (f k).continuousWithinAt.tendsto (by simpa using hi)).mono fun _ hh=>hh.le
    have hkv:site P k v (T v)≤site P i v (T v):=(same k i).mpr hi.ge
    have mem:i∈good:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bestv i).antisymm hkv |>.trans (Finset.mem_filter.mp km).2⟩
    have deg:(i.1.val:ℝ)≤k.1.val:=by exact_mod_cast maximal i mem
    filter_upwards [self_mem_nhdsWithin] with h (hp:0<h)
    unfold site at hi ⊢;nlinarith [mul_le_mul_of_nonneg_right deg hp.le]
  filter_upwards [eventually_all.mpr g] with h all
  obtain ⟨j,jv⟩:=site_attains pn x (T x)
  obtain ⟨i,iv⟩:=site_attains pn x (T x+h)
  rw [←(site_le pn k x _).antisymm (iv ▸ all i),←(site_le pn k x _).antisymm (jv ▸ best j)]
  unfold site;ring
end EAC.ResultI.StrictCone.Newton16
end
