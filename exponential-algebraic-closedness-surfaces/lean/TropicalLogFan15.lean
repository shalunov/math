module
public import TropicalPowerSign15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open Count.HP.Uniform.SurfaceSigns
variable {n:ℕ}

/-- Membership is constant on relatively open cells of a finite central
rational hyperplane arrangement. No dimension, purity or closedness is
part of this definition. -/
def SignFan (S:Set (WeightCone n)) :=
  ∃ k,∃A:Rows k n,∀w v,(∀i,sgn3 (wt (A i) w)=sgn3 (wt (A i) v))→(w∈S↔v∈S)
def semipoly (S:Set (WeightCone n)) :=
  ∃k,∃P:Fin k→MvPolynomial (Fin n) ℝ,∃Q:(Fin k→Fin 3)→Prop,
    ∀x,x∈S↔Q (fun i=>sgn3 (eval x (P i)))

private theorem nonpos_iff {x y:ℝ} (e:sgn3 x=sgn3 y) : x≤0↔y≤0 := by
  unfold sgn3 at e;split_ifs at e <;> grind

theorem ray_sign_fan {S:Set (WeightCone n)} (semi:semipoly S) :
    SignFan {w|∀ᶠ t:ℝ in atTop,expRay w t∈S} := by
  classical
  obtain ⟨k,P,Q,desc⟩:=semi
  let I:= Σ i:Fin k, (↥(P i).support)×(↥(P i).support)
  let R (x:I):Row n:=fun j=>(x.2.1.val j:ℤ)-(x.2.2.val j:ℤ)
  let e:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  refine ⟨_,R∘e,?_⟩
  intro w v same
  have get (x:I):sgn3 (wt (R x) w)=sgn3 (wt (R x) v):=by simpa using same (e.symm x)
  have rat (x:I) (u:WeightCone n):wt (R x) u=supportRate x.2.1.val u-supportRate x.2.2.val u:=by
    simp [wt,R,supportRate,sub_mul,Finset.sum_sub_distrib]
  have local' (i:Fin k): ∃s:Fin 3,
      (∀ᶠ t:ℝ in atTop,sgn3 (eval (expRay w t) (P i))=s) ∧
      ∀ᶠ t:ℝ in atTop,sgn3 (eval (expRay v t) (P i))=s := by
    let J:=↥(P i).support
    have order (a b:J):supportRate a.val w≤supportRate b.val w ↔supportRate a.val v≤supportRate b.val v:=by
      have eq:=get ⟨i,a,b⟩
      simp only [rat] at eq
      simpa using nonpos_iff eq
    obtain ⟨s,h,g⟩:=finite_exp_order_sign (fun j:J=>(P i).coeff j.val)
      (fun j:J=>supportRate j.val w) (fun j:J=>supportRate j.val v) order
    have ev (u:WeightCone n) (t:ℝ):eval (expRay u t) (P i)=
       ∑j:J,(P i).coeff j.val*Real.exp (t*supportRate j.val u):=by
        rw [eval_ray,Finset.sum_coe_sort (P i).support (fun a=>(P i).coeff a*Real.exp (t*supportRate a u))]
    exact ⟨s,h.mono (fun t ht=>by rwa [ev]),g.mono (fun t ht=>by rwa [ev])⟩
  choose s hs gs using local'
  have fixed (u:WeightCone n) (h:∀i,∀ᶠ t:ℝ in atTop,sgn3 (eval (expRay u t) (P i))=s i):
      (∀ᶠ t:ℝ in atTop,expRay u t∈S) ↔ Q s := by
    have eqs:=eventually_all.mpr h
    constructor
    · intro all
      obtain ⟨t,ht,eq⟩:=(all.and eqs).exists
      simpa only [funext eq] using (desc _).mp ht
    · intro pass
      filter_upwards [eqs] with t eq;exact (desc _).mpr ((funext eq).symm ▸ pass)
  exact (fixed w hs).trans (fixed v gs).symm

/-- Positive infinitesimal thickness does not create curved or irrational
walls: the sign of a u + b ε at 0⁺ depends exactly on sign(a u) and b. -/
theorem thin_germ_fan {S:Set (WeightCone (n+1))} (h:SignFan S) :
    SignFan {w|∀ᶠ ε:ℝ in 𝓝[>] 0,Fin.cons ε w∈S} := by
  classical
  obtain ⟨k,A,test⟩:=h
  refine ⟨k,fun i=>Fin.tail (A i),?_⟩
  intro w v eq
  have wtcons (i:Fin k) (a:ℝ) (x:WeightCone n):
      wt (A i) (Fin.cons a x)=(A i 0:ℝ)*a+wt (Fin.tail (A i)) x := by
    rw [wt,Fin.sum_univ_succ];rfl
  have one (x c:ℝ):∀ᶠ a:ℝ in 𝓝[>] 0, sgn3 (c*a+x)=if x=0 then sgn3 c else sgn3 x:=by
    by_cases hx:x=0
    · subst x
      filter_upwards [self_mem_nhdsWithin] with a (ha:0<a)
      rcases lt_trichotomy c 0 with hc|rfl|hc
      · simp [sgn3,hc,mul_neg_of_neg_of_pos hc ha]
      · simp [sgn3]
      · simp [sgn3,not_lt.mpr hc.le,not_lt.mpr (mul_pos hc ha).le,hc.ne',(mul_pos hc ha).ne']
    have lim:Tendsto (fun a:ℝ=>c*a+x) (𝓝[>] 0) (𝓝 x):=by
      have ct:Continuous (fun a:ℝ=>c*a+x):=by fun_prop
      simpa using (ct.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    rcases lt_or_gt_of_ne hx with neg|pos
    · filter_upwards [lim.eventually_lt_const neg] with a ha; simp [sgn3,hx,neg,ha]
    · filter_upwards [lim.eventually_const_lt pos] with a ha
      simp [sgn3,hx,not_lt.mpr pos.le,not_lt.mpr ha.le,ha.ne']
  have all (i):∀ᶠ a:ℝ in 𝓝[>] 0,sgn3 (wt (A i) (Fin.cons a w))=sgn3 (wt (A i) (Fin.cons a v)):=by
    let c:ℝ:=A i 0
    let x:=wt (Fin.tail (A i)) w
    let y:=wt (Fin.tail (A i)) v
    have z:x=0↔y=0:=by
      have e:sgn3 x=sgn3 y:=eq i
      unfold sgn3 at e;split_ifs at e <;> grind
    filter_upwards [one x c,one y c] with a hx hy
    rw [wtcons,wtcons];change sgn3 (c*a+x)=sgn3 (c*a+y)
    rw [hx,hy];by_cases h:x=0
    · simp [h,z.mp h]
    · have hy:y≠0:=mt z.mpr h
      simp only [h,hy,ite_false];exact eq i
  have ae:= (eventually_all.mpr all).mono (fun a ha=>test _ _ ha)
  exact Filter.eventually_congr ae

end EAC.ResultI.StrictCone
end
