module
public import WeightedRealSheetReadout15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open Normal14
variable {n d:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Every actual maximizing tie at an allowed real inverse-chart center
persists on a real neighborhood on the same sheet. Includes multiway ties
and sheets wholly lying on a boundary face. -/
theorem persistent_faces (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (P:Fin d→BP n) (dom:Dominant S (fun x i=>eval x (P i))) (A:I→Vec n→L[ℂ]ℂ):
    ∃D:BP d,D≠0 ∧ ∀u:Fin d→ℝ,eval (realBase u) D≠0→∀g:(Fin d→ℝ)→Vec n,
      ContinuousAt g u→(∀ᶠ v in 𝓝 u,g v∈S ∧ (fun i=>eval (g v) (P i))=realBase v)→
      ∀i j,leadingFace A i j (g u)→∀ᶠ v in 𝓝 u,leadingFace A i j (g v):=by
  choose D dn stable using fun s:I×I=>real_sheet_readout S pr up P dom (linearPoly (A s.1-A s.2))
  refine ⟨∏s,D s,Finset.prod_ne_zero_iff.mpr (fun s _=>dn s),?_⟩
  intro u du g cg fr i j face
  have d (s:I×I):eval (realBase u) (D s)≠0:=Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using du) s (Finset.mem_univ _)
  have equality (k l:I) (eq:(A k (g u)).im=(A l (g u)).im):∀ᶠ v in 𝓝 u,(A k (g v)).im=(A l (g v)).im:=by
    have r:=stable (k,l) u (d _) g cg fr (by simpa only [linearPoly_eval,ContinuousLinearMap.sub_apply,Complex.sub_im,sub_eq_zero] using eq)
    simpa only [linearPoly_eval,ContinuousLinearMap.sub_apply,Complex.sub_im,sub_eq_zero] using r
  have s (k:I):∀ᶠ v in 𝓝 u,(A k (g v)).im≤(A i (g v)).im:=by
    rcases (face.2 k).lt_or_eq with lt|eq
    · exact ((Complex.continuous_im.continuousAt.comp ((A k).continuous.continuousAt.comp cg)).eventually_lt
        (Complex.continuous_im.continuousAt.comp ((A i).continuous.continuousAt.comp cg)) lt).mono (fun z h=>h.le)
    · exact (equality _ _ eq).mono (fun _ h=>h.le)
  exact (equality _ _ face.1).and (eventually_all.mpr s)

theorem generic_contact_sheet (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    (dom:Dominant S (fun x=>![(A i-A j) x,(B k-B l) x])):
    ∃D:BP 2,D≠0 ∧ ∀x∈S,leadingFace A i j x→leadingFace B k l x→
      let P:=edgePolys A B i j k l
      let π:=fun v=>fun r=>eval v (P r)
      let u:=fun r=>(π x r).re
      eval (π x) D≠0→∃g:Vec 2→Vec n,g (realBase u)=x ∧ AnalyticAt ℂ g (realBase u) ∧
        (∀ᶠ v in 𝓝 (realBase u),g v∈S ∧ π (g v)=v) ∧
        ∀ᶠ v in 𝓝 u,leadingFace A i j (g (realBase v)) ∧ leadingFace B k l (g (realBase v)):=by
  let P:=edgePolys A B i j k l
  let π:=fun x:Vec n=>fun r=>eval x (P r)
  have pp (x:Vec n):π x=![(A i-A j) x,(B k-B l) x]:=by funext r;fin_cases r <;>simp [π,P,edgePolys]
  have eq:π=(fun x=>![(A i-A j) x,(B k-B l) x]):=funext pp
  have hd:Dominant S π:=eq ▸ dom
  obtain ⟨da,an,sa⟩:=persistent_faces S pr up P hd A
  obtain ⟨db,bn,sb⟩:=persistent_faces S pr up P hd B
  obtain ⟨D,dn,_,fr⟩:=prescribed_projection_atlas S pr up P hd
  refine ⟨da*db*D,mul_ne_zero (mul_ne_zero an bn) dn,?_⟩
  intro x xs fa fb
  dsimp only;intro good
  let u:Fin 2→ℝ:=fun r=>(π x r).re
  have r:realBase u=π x:=by
    funext s;apply Complex.ext
    · rfl
    · change 0=(π x s).im;rw [pp];fin_cases s <;>simp [Complex.sub_im,fa.1,fb.1]
  have nd:eval (realBase u) da*eval (realBase u) db*eval (realBase u) D≠0:=by simpa only [r,map_mul] using good
  obtain ⟨F⟩:=fr (realBase u) (right_ne_zero_of_mul nd)
  have mem:x∈S∩π ⁻¹' {realBase u}:=⟨xs,r.symm⟩
  rw [F.good.self_of_nhds.2.2] at mem;obtain ⟨h,hx⟩:=mem
  change F.g h (realBase u)=x at hx
  have bank:∀ᶠ v in 𝓝 (realBase u),F.g h v∈S ∧ π (F.g h v)=v:=by
    filter_upwards [F.good] with v hv
    change F.g h v∈S∩π ⁻¹' {v};rw [hv.2.2];exact mem_range_self h
  let g:=F.g h
  have ag:=F.good.self_of_nhds.1 h
  have creal:=ag.continuousAt.comp (realBase_cont.continuousAt (x:=u))
  have realbank:=realBase_cont.continuousAt.tendsto.eventually bank
  exact ⟨g,hx,ag,bank,(sa u (left_ne_zero_of_mul (left_ne_zero_of_mul nd)) (g∘realBase) creal realbank i j (by change leadingFace A i j (F.g h (realBase u));rw [hx];exact fa)).and
    (sb u (right_ne_zero_of_mul (left_ne_zero_of_mul nd)) (g∘realBase) creal realbank k l (by change leadingFace B k l (F.g h (realBase u));rw [hx];exact fb))⟩
end EAC.ResultI.Weighted15.Fan
end
