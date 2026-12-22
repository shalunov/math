module
public import StrictLocalResolution16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Kummer Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {n:ℕ} {J:Type} [Fintype J]

theorem simultaneous_germ (P:J→BP n) (np:∀j,P j≠0) (p:Vec n)
    {I:Type} (F:Ultrafilter I) (x:I→Vec n) (xp:Tendsto x F (𝓝 p)):
    ∃h:Vec n→Vec n,h 0=p ∧ AnalyticAt ℂ h 0 ∧ (∀j,IsMonomial (polyfn (P j)∘h)) ∧
      ∃v:I→Vec n,Tendsto v F (𝓝 0) ∧ (h∘v)=ᶠ[F]x:=by
  classical
  let Q:=∏j,P j
  obtain ⟨h,h0,ah,m,v,vt,e⟩:=polynomial_preparation n Q (Finset.prod_ne_zero_iff.mpr (fun j _=>np j)) p I F x xp
  refine ⟨h,h0,ah,fun j=>?_,v,vt,e⟩
  have dvd:P j∣Q:=Finset.dvd_prod_of_mem P (Finset.mem_univ j)
  obtain ⟨L,hL⟩:=dvd
  apply mon_factor (AnalyticAt.comp (f:=h) (polynomial_analytic (P j) _) ah) (AnalyticAt.comp (f:=h) (polynomial_analytic L _) ah) m
  apply Eventually.of_forall;intro t
  change MvPolynomial.eval (h t) (P j)*MvPolynomial.eval (h t) L=MvPolynomial.eval (h t) Q
  rw [hL,map_mul]

abbrev dimFace (s:Finset (Fin n)):=Fintype.card {j:Fin n//j∉s}
def face (s:Finset (Fin n)) (z:Vec (dimFace s)):Vec n:=fun j=>
  if h:j∈s then 0 else z (Fintype.equivFin _ ⟨j,h⟩)
def restrictFace (s:Finset (Fin n)) (z:Vec n):Vec (dimFace s):=fun k=>z (((Fintype.equivFin {j:Fin n//j∉s}).symm k).val)
theorem face_zero (s:Finset (Fin n)):face s 0=0:=by ext j;simp [face]
theorem restrict_zero (s:Finset (Fin n)):restrictFace s 0=0:=rfl
theorem face_an (s:Finset (Fin n)):AnalyticAt ℂ (face s) 0:=by
  apply analyticAt_pi_iff.mpr;intro j
  by_cases h:j∈s
  · simpa [face,h] using (analyticAt_const (x:= (0:Vec (dimFace s))) (v:=(0:ℂ)) (𝕜:=ℂ))
  simpa [face,h] using (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (dimFace s)→_) 0 from analyticAt_id) (Fintype.equivFin _ ⟨j,h⟩))
theorem face_restrict (s:Finset (Fin n)) {z:Vec n} (hz:∀i∈s,z i=0):
    face s (restrictFace s z)=z:=by
  funext j;by_cases h:j∈s
  · simp [face,h,hz j h]
  simp [face,h,restrictFace]
set_option backward.isDefEq.respectTransparency false in
theorem mono_face (s:Finset (Fin n)) (a:Fin n→ℕ)
    (no:∀j∈s,a j=0) (z:Vec (dimFace s)):
    monom a (face s z)=monom (fun k=>a (((Fintype.equivFin {j:Fin n//j∉s}).symm k).val)) z:=by
  classical
  let e:=Fintype.equivFin {j:Fin n//j∉s}
  let F (j:Fin n):=(face s z j)^a j
  change (∏j,F j)=_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j=>j∈s) F]
  conv_lhs =>
    lhs
    equals 1 => apply Finset.prod_eq_one;intro j _;simp [F,no j.val j.property]
  rw [one_mul]
  change (∏j:{j:Fin n//j∉s},F j)=∏k,z k^a (e.symm k).val
  rw [←Equiv.prod_comp e];apply Finset.prod_congr rfl;intro j _
  simp [F,face,j.2,e]
theorem mono_face_zero (s:Finset (Fin n)) (a:Fin n→ℕ) {j:Fin n} (hj:j∈s) (ha:a j≠0) (z:Vec (dimFace s)):
    monom a (face s z)=0:=Finset.prod_eq_zero (Finset.mem_univ j) (by simp [face,hj,ha])

end EAC.ResultI.Toric16.Blow
end
