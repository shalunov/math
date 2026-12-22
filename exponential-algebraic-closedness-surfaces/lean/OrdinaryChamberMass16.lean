module
public import OrdinaryLinearBranches16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14
variable {d:ℕ}
theorem common_left_face (P:Polynomial (BP d)) (pn:P≠0) (T:WeightCone d→ₗ[ℝ]ℝ) (v w:WeightCone d)
    (eq:∀i j:Sites P,term P T i v≤term P T j v ↔ term P T i w≤term P T j w):
    ∃k:Sites P,∀x∈({v,w}:Set (WeightCone d)),∀ᶠh:ℝ in 𝓝[>] 0,
      newtonHeight P pn x (T x-h)-newtonHeight P pn x (T x) = -(k.1.val:ℝ)*h:=by
  let good:Finset (Sites P):=Finset.univ.filter (fun k=>site P k v (T v)=newtonHeight P pn v (T v))
  have ne:good.Nonempty:=by obtain ⟨k,hit⟩:=site_attains pn v (T v);exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
  obtain ⟨k,km,maximal⟩:=Finset.exists_min_image good (fun k=>k.1.val) ne
  have bestv:∀i:Sites P,site P i v (T v)≤site P k v (T v):=fun i=>(site_le pn i v _).trans_eq (Finset.mem_filter.mp km).2.symm
  refine ⟨k,fun x hx=>?_⟩
  have same (i j:Sites P):site P i v (T v)≤site P j v (T v)↔site P i x (T x)≤site P j x (T x):=by
    rcases hx with h|h
    · subst x;exact Iff.rfl
    have xw:x=w:=h;subst x;simpa only [term_at] using eq i j
  have best (i:Sites P):site P i x (T x)≤site P k x (T x):=(same i k).mp (bestv i)
  have g (i:Sites P):∀ᶠh:ℝ in 𝓝[>] 0,site P i x (T x-h)≤site P k x (T x-h):=by
    rcases (best i).lt_or_eq with hi|hi
    · have f (j:Sites P):Continuous (fun h:ℝ=>site P j x (T x-h)):=by unfold site;fun_prop
      exact ((f i).continuousWithinAt.tendsto.eventually_lt (f k).continuousWithinAt.tendsto (by simpa using hi)).mono fun _ hh=>hh.le
    have hkv:site P k v (T v)≤site P i v (T v):=(same k i).mpr hi.ge
    have mem:i∈good:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bestv i).antisymm hkv |>.trans (Finset.mem_filter.mp km).2⟩
    have deg:(k.1.val:ℝ) ≤ i.1.val:=by exact_mod_cast maximal i mem
    filter_upwards [self_mem_nhdsWithin] with h (hp:0<h)
    unfold site at hi ⊢;nlinarith [mul_le_mul_of_nonneg_right deg hp.le]
  filter_upwards [eventually_all.mpr g] with h all
  obtain ⟨j,jv⟩:=site_attains pn x (T x)
  obtain ⟨i,iv⟩:=site_attains pn x (T x-h)
  rw [←(site_le pn k x _).antisymm (iv ▸ all i),←(site_le pn k x _).antisymm (jv ▸ best j)]
  unfold site;ring
theorem hinge_left (u:Fin n→ℝ) (s:ℝ):∀ᶠ h:ℝ in 𝓝[>] 0,
    hinge u (s-h)-hinge u s=((Finset.univ.filter (fun i=>u i<s)).card:ℝ)*(-h):=by
  have one (i:Fin n):∀ᶠ h:ℝ in 𝓝[>] 0,max (s-h) (u i)-max s (u i)=(if u i<s then -h else 0):=by
    by_cases hi:u i<s
    · have z:0<s-u i:=by linarith
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds z)] with h (lt:h<s-u i)
      rw [if_pos hi,max_eq_left hi.le,max_eq_left (show u i≤s-h by linarith)];ring
    filter_upwards [self_mem_nhdsWithin] with h (hp:0<h)
    rw [if_neg hi,max_eq_right (le_of_not_gt hi),max_eq_right (show s-h≤u i by linarith),sub_self]
  filter_upwards [eventually_all.mpr one] with h e
  rw [hinge,hinge,←Finset.sum_sub_distrib,Finset.sum_congr rfl (fun i _=>e i)]
  simp [←Finset.sum_filter]

end EAC.ResultI.StrictCone.Newton16
end
