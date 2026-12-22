module
public import TropicalActualFan15
public import StrictRateBases14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Star16
open Count.HP.Uniform.SurfaceSigns
variable {n:ℕ} {W:Set (Point n)}
def lexNeg (a w:WeightCone n) (r:Row n):=wt r a<0 ∨ wt r a=0 ∧ wt r w<0
theorem row_neg (r:Row n) (v:WeightCone n):wt (-r) v= -wt r v:=by simp [wt,←Finset.sum_neg_distrib]
theorem aff (r:Row n) (a w:WeightCone n) (s:ℝ):
    wt r (s•a+w)=s*wt r a+wt r w:=by
  simp [wt,Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_left_comm]
theorem lex_eventual (a w:WeightCone n) (r:Row n):
    ∀ᶠ t:ℝ in atTop,wt r (t•a+w)<0 ↔ lexNeg a w r:=by
  rcases lt_trichotomy (wt r a) 0 with h|h|h
  · filter_upwards [eventually_gt_atTop (-wt r w / wt r a)] with t ht
    have lt: t*wt r a< -wt r w:=(div_lt_iff_of_neg h).mp ht
    simp [aff,lexNeg,h,show t*wt r a+wt r w<0 by linarith]
  · simp [lexNeg,h,aff]
  filter_upwards [eventually_gt_atTop (-wt r w / wt r a)] with t ht
  have lt: -wt r w<t*wt r a:=(div_lt_iff₀ h).mp ht
  simp [aff,lexNeg,h.ne',not_lt.mpr h.le,show ¬t*wt r a+wt r w<0 by linarith]

theorem sign_interp {u v:ℝ} (neg:v<0→u<0) (pos:0<v→0<u) {t:ℝ} (tp:0<t):
    sgn3 u=sgn3 (t*u+v):=by
  rcases lt_trichotomy v 0 with h|h|h
  · have q:=neg h;have ht:t*u+v<0:=by nlinarith [mul_neg_of_pos_of_neg tp q]
    simp [sgn3,q,ht]
  · subst v;rcases lt_trichotomy u 0 with h|h|h
    · simp [sgn3,h,mul_neg_of_pos_of_neg tp h]
    · simp [sgn3,h]
    simp [sgn3,not_lt.mpr h.le,h.ne',not_lt.mpr (mul_pos tp h).le,(mul_pos tp h).ne']
  have q:=pos h;have ht:0<t*u+v:=add_pos (mul_pos tp q) h
  simp [sgn3,not_lt.mpr q.le,q.ne',not_lt.mpr ht.le,ht.ne']

/-- Two levels of small-character tests imply eventual inclusion of the
*entire translated ray* in the actual tropicalization, not just a point
obeying an arbitrarily prescribed finite approximation of its direction. -/
theorem lex_ray (hc:ClosedG W) (hi:Irred W) (a w:WeightCone n)
    (small:∀{k:ℕ} (b:Rows k n),(∀j,lexNeg a w (b j))→∀δ:ℝ,0<δ→∃p∈W,∀j,‖chi (b j) p.2‖<δ):
    ∀ᶠ t:ℝ in atTop,t•a+w∈Trop W:=by
  classical
  obtain ⟨k,A,test⟩:=actual_trop_fan hc hi
  let R (i:Fin k×Bool):Row n:=if i.2 then -(A i.1) else A i.1
  let J:Type:={i:Fin k×Bool//lexNeg a w (R i)}
  letI:Fintype J:=Fintype.ofFinite _
  let e:Fin (Fintype.card J)≃J:=(Fintype.equivFin J).symm
  let b (i:Fin (Fintype.card J)):=R (e i).val
  obtain ⟨u,ut,hu⟩:=finite_cone_realized hc b (small b (fun i=>(e i).property))
  have hit (j) (lex:lexNeg a w (R j)):wt (R j) u<0:=by
    have h:=hu (e.symm ⟨j,lex⟩);dsimp only [b] at h;rw [e.apply_symm_apply] at h;linarith
  filter_upwards [eventually_all.mpr (fun j=>lex_eventual a w (R j))] with t dt
  let v:=t•a+w
  have strict (j) (hv:wt (R j) v<0):wt (R j) u<0:=hit _ ((dt j).mp hv)
  have all (s:ℝ) (sp:0<s):s•u+v∈Trop W:=by
    refine (test u _ (fun i=>?_)).mp ut;rw [aff]
    apply sign_interp _ _ sp
    · exact strict (i,false)
    intro hy
    have hx:wt (R (i,true)) v<0:=by simpa [R,row_neg] using hy
    have hh:=strict (i,true) hx;simpa [R,row_neg] using hh
  have ht:Tendsto (id:ℝ→ℝ) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have hv:Tendsto (fun s:ℝ=>s•u+v) (𝓝[>]0) (𝓝 v):=by simpa using (ht.smul_const u).add_const v
  exact (closed_trop W).mem_of_tendsto hv ((show ∀ᶠ s:ℝ in 𝓝[>]0,0<s from self_mem_nhdsWithin).mono all)
end EAC.ResultI.StrictCone.Star16
end
