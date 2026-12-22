module
public import WeightedUniformOrders16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Local
def isoF {p n:ℕ}(R:Space p→Space n→Prop)(q:Space p)(x:Space n):Prop:=
  R q x ∧ ∃r:ℝ,0<r ∧ ∀y,box y x r→R q y→y=x
theorem iso_coded {p n:ℕ}{R:Space p→Space n→Prop}(fmt:codedFibres R):codedFibres (isoF R):=by
  intro X U q x hq hx
  apply (fmt hq hx).conj
  apply exR (fun u r=>0<r ∧ ∀y,box y (x u) r→R (q u) y→y=x u)
  let rr:=read_tuple U 1 0
  apply (Local.lt (lit 0) rr).conj
  apply allV (U:=extra U 1) (fun (a : X × Point 1) y=>box y (x a.1) (readV a.2 0)→R (q a.1) y→y=x a.1)
  let yy:=read_tuple (extra U 1) n
  let xx:Tuple (extra (extra U 1) n) (fun u=>x u.1.1):=fun j=>wc (wc (hx j) _) _
  let qq:Tuple (extra (extra U 1) n) (fun u=>q u.1.1):=fun j=>wc (wc (hq j) _) _
  exact impl (box_form yy xx (wc rr n)) (impl (fmt qq yy) (same yy xx))

theorem iso_discrete {p n:ℕ}(R:Space p→Space n→Prop)(q:Space p):IsDiscrete {x|isoF R q x}:=by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr;intro x hx
  obtain ⟨r,rp,rt⟩:=hx.2
  refine ⟨ball x r,isOpen_ball,Set.ext fun y=>?_⟩
  constructor
  · intro hy;exact rt y ((box_iff rp).mpr hy.1) hy.2.1
  · rintro rfl;exact ⟨mem_ball_self rp,hx⟩

theorem original_order_bound {p n:ℕ}{R:Space p→Space n→Prop}(fmt:codedFibres R):
    ∃B:ℕ,∀(I:Type)[Fintype I](m:I→ℕ)(pos:∀i,0<m i)(f:I→ℂ→ℂ)(c:I→ℂ)
      (an:∀i,AnalyticAt ℂ (f i) (c i))(ord:∀i,analyticOrderAt (f i) (c i)=(m i:ℕ∞))
      (U:I→Set ℂ)(op:∀i,U i∈𝓝 (c i))(q:I→ℂ→Space n)
      (sep:∀i j,∀z∈U i,∀w∈U j,f i z≠0→f j w≠0→q i z=q j w→i=j ∧ z=w)
      (params:ℂ→Space p)
      (isolated:∀i,∀z∈U i,f i z≠0→deriv (f i) z≠0→isoF R (params (f i z)) (q i z)),
      ∑i,m i≤B:=by
  obtain ⟨B,bnd⟩:=point_count (iso_coded fmt)
  refine ⟨B,?_⟩;intro I fi m pos f c an ord U op q sep params iso
  exact bound_orders pos f c an ord U op q sep (fun v=>isoF R (params v)) iso B
    (Filter.Eventually.of_forall (fun v=>bnd _ (iso_discrete R (params v))))
end EACJensen16
end
