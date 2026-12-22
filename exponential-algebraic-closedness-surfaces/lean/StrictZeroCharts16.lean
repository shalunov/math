module
public import StrictMarkedPreparation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Kummer Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {n:ℕ}

theorem classify_face (s:Finset (Fin n)) (f:Vec n→ℂ) (m:IsMonomial f):
    ((f∘face s)=ᶠ[𝓝 0]0) ∨ IsMonomial (f∘face s):=by
  classical
  obtain ⟨a,u,au,nu,e⟩:=m
  have zero:=face_zero s
  have t:Tendsto (face s) (𝓝 0) (𝓝 0):=by simpa only [zero] using (face_an s).continuousAt.tendsto
  by_cases ok:∀j∈s,a j=0
  · right
    refine ⟨fun k=>a (((Fintype.equivFin {j:Fin n//j∉s}).symm k).val),u∘face s,AnalyticAt.comp (f:=face s) (zero.symm ▸ au) (face_an s),by simpa only [Function.comp_apply,zero] using nu,?_⟩
    filter_upwards [t.eventually e] with z ez
    change f (face s z)=_*_;rw [ez,mono_face _ _ ok];rfl
  left;push_neg at ok;obtain ⟨j,hj,ha⟩:=ok
  filter_upwards [t.eventually e] with z ez
  change f (face s z)=0;rw [ez,mono_face_zero s a hj ha,zero_mul]

/-- Monomialize an arbitrary finitely-described affine variety, restricting
the proper ambient chart to the *actual* coordinate subspace containing a
lift. The projected subset is not an extraneous component. Marks nonvanishing
on the sampled stratum remain genuine monomial units on the resulting chart. -/
theorem zero_charts {J K I:Type} [Fintype J] [Fintype K]
    (E:J→BP n) (M:K→BP n) (e0:∀j,E j≠0) (m0:∀j,M j≠0)
    (p:Vec n) (F:Ultrafilter I) (x:I→Vec n) (xp:Tendsto x F (𝓝 p))
    (eqs:∀ᶠ i in F,∀j,polyfn (E j) (x i)=0) (marks:∀ᶠ i in F,∀j,polyfn (M j) (x i)≠0):
    ∃d≤n,∃h:Vec d→Vec n,h 0=p ∧ AnalyticAt ℂ h 0 ∧
       (∀ᶠ z in 𝓝 0,∀j,polyfn (E j) (h z)=0) ∧ (∀j,IsMonomial (polyfn (M j)∘h)) ∧
       ∃v:I→Vec d,Tendsto v F (𝓝 0) ∧ (h∘v)=ᶠ[F]x:=by
  classical
  let P:J⊕K→BP n:=Sum.elim E M
  obtain ⟨g,g0,ag,mono,w,wt,we⟩:=simultaneous_germ P (fun j=>Sum.rec (motive:=fun j=>P j≠0) e0 m0 j) p F x xp
  have pick:∀ᶠ i in F,∃s:Finset (Fin n),∀j,j∈s↔w i j=0:=
    Eventually.of_forall (fun i=>⟨Finset.univ.filter (fun j=>w i j=0),by simp⟩)
  obtain ⟨s,hs⟩:=F.eventually_exists_iff.mp pick
  let d:=dimFace s
  let h:=g∘face s
  let v:=restrictFace s∘w
  have vt:Tendsto v F (𝓝 0):=tendsto_pi_nhds.mpr (fun j=>tendsto_pi_nhds.mp wt _)
  have ve:(h∘v)=ᶠ[F]x:=by
    filter_upwards [hs,we] with i a b
    change g (face s (restrictFace s (w i)))=x i
    rw [face_restrict s (fun j hj=>(a j).mp hj)];exact b
  have tor:∀ᶠ i in F,Torus (v i):=by
    filter_upwards [hs] with i a;intro j
    exact fun z=>((Fintype.equivFin {j:Fin n//j∉s}).symm j).property ((a _).mpr z)
  refine ⟨d,by simpa [d,dimFace] using (Fintype.card_subtype_le (fun j:Fin n=>j∉s)),h,by simp [h,face_zero,g0],AnalyticAt.comp (f:=face s) ((face_zero s).symm ▸ ag) (face_an s),?_,?_,v,vt,ve⟩
  · apply eventually_all.mpr;intro j
    rcases classify_face s (polyfn (E j)∘g) (mono (.inl j)) with yes|no
    · exact yes
    exfalso
    have nz:=vt.eventually (mon_nonzero _ no)
    obtain ⟨i,a,b,c,e⟩:=(nz.and (tor.and (eqs.and ve))).exists
    exact (a b) (show polyfn (E j) (h (v i))=0 by rw [show h (v i)=x i from e];exact c j)
  intro j
  rcases classify_face s (polyfn (M j)∘g) (mono (.inr j)) with no|yes
  · obtain ⟨i,a,b,c⟩:=((vt.eventually no).and (marks.and ve)).exists
    apply False.elim (b j ?_);rw [←show h (v i)=x i from c];exact a
  exact yes
end EAC.ResultI.Toric16.Blow
end
