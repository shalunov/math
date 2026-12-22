module
public import OrdinaryChamberWeights16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d n k:ℕ} {W:Set (Point n)}
def massSum (J:Finset (Branch d n)) (c:Branch d n→ℕ) (f:WeightCone n→ℝ)(v:WeightCone d):ℝ:=
  ∑j∈J,(c j:ℝ)*f (j v)
def slide (v u:WeightCone d)(t:ℝ):WeightCone d:=v+t • u
def upperFlux (J:Finset (Branch d n)) (c:Branch d n→ℕ) (a:Fin n→ℕ) (s:ℝ) (o w:WeightCone d):ℝ:=
  ∑j∈J,if s<probe a (j o) then (c j:ℝ)*probe a (j w) else 0
theorem scalar_slide (a:Fin n→ℕ) (j:Branch d n) (o w:WeightCone d) (t:ℝ):
    probe a (j (slide o w t))=probe a (j o)+t*probe a (j w):=by
  simp only [←probeMap_val,slide,map_add,map_smul,smul_eq_mul]
theorem sum_hits (Z:Fin k→WeightCone n)(g:WeightCone n→ℝ)(J:Finset (Branch d n)) (v:WeightCone d)
    (cov:∀i,∃j∈J,j v=Z i) (inj:Set.InjOn (fun f:Branch d n=>f v) J):
    massSum J (fun j=>hits Z (j v)) g v=∑i,g (Z i):=by
  have one (j:Branch d n):(hits Z (j v):ℝ)*g (j v)=∑i:Fin k,if Z i=j v then g (j v) else 0:=by
    simp [hits,←Finset.sum_filter];left;congr 1;ext i;simp
  simp only [massSum,one];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  obtain ⟨j,hj,eq⟩:=cov i
  rw [Finset.sum_eq_single_of_mem j hj,if_pos eq.symm,eq]
  intro u hu other;exact if_neg (fun same=>other (inj hu hj (same.symm.trans eq.symm)))
theorem weighted_profile (L:Layout W d) (v:WeightCone d) (U) (ok:Matching L.h v U) (a:Fin n→ℕ)
    (inj:Set.InjOn (fun f:Branch d n=>f v) L.jets) (c:Branch d n→ℕ) (same:∀j∈L.jets,c j=hits U (j v)) (s:ℝ):
    profile L.h a v s=massSum L.jets c (fun x=>max s (probe a x)) v:=by
  rw [←ok.1 a]
  change (∑i,max s (probe a (U i)))=_
  rw [←sum_hits U (fun x=>max s (probe a x)) L.jets v (fun i=>by obtain ⟨j,jf,at'⟩:=L.covers _ (ok.2 i).1;exact ⟨j,jf,(ok.2 i).2 ▸ at'⟩) inj]
  apply Finset.sum_congr rfl;intro j jf;rw [same j jf]

theorem local_flux (J:Finset (Branch d n)) (c:Branch d n→ℕ) (a:Fin n→ℕ) (s:ℝ) (o w:WeightCone d)
    (clear:∀j∈J,probe a (j o)≠s):∀ᶠt:ℝ in 𝓝 0,
    massSum J c (fun x=>max s (probe a x)) (slide o w t)=
    massSum J c (fun x=>max s (probe a x)) o+t*upperFlux J c a s o w:=by
  have each (j:Branch d n)(jf:j∈J):∀ᶠt:ℝ in 𝓝 0,
    (c j:ℝ)*max s (probe a (j (slide o w t)))=(c j:ℝ)*max s (probe a (j o))+
    t*(if s<probe a (j o) then (c j:ℝ)*probe a (j w) else 0):=by
    have lim:Tendsto (fun t:ℝ=>probe a (j o)+t*probe a (j w)) (𝓝 0) (𝓝 (probe a (j o))):=by
      have ct:Continuous (fun t:ℝ=>probe a (j o)+t*probe a (j w)):=by fun_prop
      simpa only [zero_mul,add_zero] using ct.continuousAt (x:=0).tendsto
    rcases lt_or_gt_of_ne (clear j jf) with low|up
    · filter_upwards [lim.eventually_lt_const low] with t h
      rw [scalar_slide,max_eq_left h.le,max_eq_left low.le,if_neg low.not_gt];ring
    filter_upwards [lim.eventually_const_lt up] with t h
    rw [scalar_slide,max_eq_right h.le,max_eq_right up.le,if_pos up];ring
  filter_upwards [J.eventually_all.mpr each] with t all
  simp only [massSum,upperFlux,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl all
end EAC.ResultI.StrictCone.Newton16
end
