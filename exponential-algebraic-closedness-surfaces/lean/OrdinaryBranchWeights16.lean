module
public import OrdinaryChamberMass16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14
variable {n d:ℕ} {S:Set (Vec n)} {P:Fin d→BP n}
def upCount {k:ℕ} (U:Fin k→ℝ)(s:ℝ):ℕ:=(Finset.univ.filter (fun i=>U i≤s)).card
def lowCount {k:ℕ} (U:Fin k→ℝ)(s:ℝ):ℕ:=(Finset.univ.filter (fun i=>U i<s)).card
def hits {n:ℕ} {α:Type*} (x:Fin n→α) (p:α):ℕ:=(Finset.univ.filter (fun i=>x i=p)).card
theorem counts_split {k:ℕ} (U:Fin k→ℝ) (s:ℝ):upCount U s=lowCount U s+hits U s:=by
  have eq:Finset.univ.filter (fun i=>U i≤s)=(Finset.univ.filter (fun i=>U i<s))∪(Finset.univ.filter (fun i=>U i=s)):=by
    ext i;simp [le_iff_lt_or_eq]
  unfold upCount lowCount hits;rw [eq,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr;intro i l e
  exact (Finset.mem_filter.mp l).2.ne (Finset.mem_filter.mp e).2

theorem scalar_chamber_counts (h:Weighted15.RootChart S P) (a:Fin n→ℕ)
    (T:WeightCone d→ₗ[ℝ]ℝ) (v w:WeightCone d)
    (U V:Fin h.m.natDegree→ℝ) (hu:hinge U=profile h a v) (hv:hinge V=profile h a w)
    (orders:∀i j:Sites (observant h a),term _ T i v≤term _ T j v ↔ term _ T i w≤term _ T j w):
    hits U (T v)=hits V (T w):=by
  let F:=observant h a
  have pn:F≠0:=fun z=>active_coefficient h a (by rw [show observant h a=0 from z,coeff_zero])
  obtain ⟨k,right⟩:=common_face F pn T v w orders
  obtain ⟨j,left⟩:=common_left_face F pn T v w orders
  have recover (p:WeightCone d) (hm:p∈({v,w}:Set (WeightCone d))) (Y:Fin h.m.natDegree→ℝ) (id:hinge Y=profile h a p):
      upCount Y (T p)=k.1.val ∧ lowCount Y (T p)=j.1.val:=by
    have positive:∀ᶠt:ℝ in 𝓝[>] 0,0<t:=self_mem_nhdsWithin
    obtain ⟨t,pos,r,l,r',l'⟩:=(positive.and ((right p hm).and ((left p hm).and ((hinge_right Y (T p)).and (hinge_left Y (T p)))))).exists
    change 0<t at pos
    rw [id] at r' l'
    unfold profile at r' l'
    change newtonHeight F pn p _ - _ - (newtonHeight F pn p _ - _)=(upCount Y (T p):ℝ)*t at r'
    change newtonHeight F pn p _ - _ - (newtonHeight F pn p _ - _)=(lowCount Y (T p):ℝ)*(-t) at l'
    have re:(upCount Y (T p):ℝ)*t=(k.1.val:ℝ)*t:=by linarith only [r,r']
    have le:(lowCount Y (T p):ℝ)*t=(j.1.val:ℝ)*t:=by linarith only [l,l']
    exact ⟨by exact_mod_cast mul_right_cancel₀ pos.ne' re,by exact_mod_cast mul_right_cancel₀ pos.ne' le⟩
  obtain ⟨a1,a2⟩:=recover v (by simp) U hu
  obtain ⟨b1,b2⟩:=recover w (by simp) V hv
  have :=counts_split U (T v);have :=counts_split V (T w);omega

theorem positive_probe {F:Finset (Branch d n)}:
    ∃a:Fin n→ℕ,Set.InjOn (fun j:Branch d n=> fun v=>probe a (j v)) F:=by
  let pairs:=(F×ˢF).filter (fun p=>p.1≠p.2)
  have differs (p:↥pairs):∃v:WeightCone d,p.val.1 v≠p.val.2 v:=by
    by_contra! h;exact (Finset.mem_filter.mp p.2).2 (LinearMap.ext h)
  choose v diff using differs
  let Δ:=fun p:↥pairs=>p.val.1 (v p)-p.val.2 (v p)
  obtain ⟨b,bp,nonzero⟩:=Ordinary16.positive_one (Finset.univ.image Δ) (by
    rintro _ h;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp h;exact sub_ne_zero.mpr (diff p))
  let a:=fun i=>(b i).toNat
  have ab:(fun i=>(a i:ℤ))=b:=funext fun i=>Int.toNat_of_nonneg (bp i).le
  refine ⟨a,fun f ff g gf eq=>?_⟩
  by_contra ne
  let p:↥pairs:=⟨(f,g),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ff,gf⟩,ne⟩⟩
  apply nonzero _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have ord:=congrFun eq (v p)
  change wt b (f (v p)-g (v p))=0
  change probe a (f (v p))=probe a (g (v p)) at ord
  change wt (fun i=>(a i:ℤ)) _=wt (fun i=>(a i:ℤ)) _ at ord
  rw [ab] at ord
  simp only [wt,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] at ord ⊢
  exact sub_eq_zero.mpr ord
end EAC.ResultI.StrictCone.Newton16
end
