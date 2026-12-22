module
public import StrictDistinctWeights15
@[expose] public section
noncomputable section
open Set Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n m:ℕ}

/-- All coefficients become regular together (one common projective factor). -/
def clearEntries {R:Type*} [CommRing R] (A Q:Fin m→R) (j:Fin m):R:=A j*∏i∈Finset.univ.erase j,Q i

theorem eval_clear_entries {R:Type*} [CommRing R] [Algebra ℂ R] (τ:R→ₐ[ℂ]ℂ) (A Q:Fin m→R)
    (nQ:∀j,τ (Q j)≠0) (j:Fin m) :
    τ (clearEntries A Q j)=(∏i,τ (Q i))*(τ (A j)/τ (Q j)) := by
  rw [clearEntries,map_mul,map_prod,←Finset.mul_prod_erase Finset.univ (fun i=>τ (Q i)) (Finset.mem_univ j)]
  field_simp [nQ j]

/-- Genuine simultaneous projective coefficients with distinct monomials and no denominators.
The sole price is shrinking the parameter open to fix their exact support. -/
theorem canonical_chow_data {B:Set (Vec a)} [IsDomain (CoordRing B)] (c:ChowData B n) :
    ∃u:ChowData B n,u.d=c.d ∧ Function.Injective u.w ∧ (∀i,u.Q i=1) ∧
    ∃h:CoordRing B,h≠0 ∧∀(Y:Set (Vec (a+n))) (τ:CoordRing B→ₐ[ℂ]ℂ),
      τ h≠0 → c.valid Y τ→u.valid Y τ := by
  obtain ⟨k,w,inj,tag,eq⟩:=distinct_weights c.w
  let N:=gather tag (clearEntries c.A c.Q)
  let u:ChowData B n:=⟨c.d,k,w,N,fun _=>1⟩
  let p (i:Fin k):=if N i=0 then (1:CoordRing B) else N i
  have np (i:Fin k):p i≠0:=by by_cases e:N i=0 <;> simp [p,e]
  refine ⟨u,rfl,inj,fun _=>rfl,∏i,p i,Finset.prod_ne_zero_iff.mpr (fun i _=>np i),fun Y τ live val=>?_⟩
  obtain ⟨ne,pureX,den,supp,nz,hit⟩:=val
  let scale:=∏i,τ (c.Q i)
  have pos:scale≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>den i)
  have same (H):HEval w (fun i=>τ (N i)) H=scale*HEval c.w (c.coeffs τ) H:=by
    have coordinates:(fun i=>τ (N i))=gather tag (scale • c.coeffs τ):=by
      funext i;rw [show N i=gather tag (clearEntries c.A c.Q) i from rfl,eval_gather]
      congr 1;funext j;exact eval_clear_entries τ c.A c.Q den j
    rw [coordinates,gather_heval,show (fun i=>w (tag i))=c.w from funext eq,heval_multiple]
  change _ ∧ _ ∧ (∀i:Fin k,τ 1≠0) ∧ (∀i,τ (N i)/τ 1≠0 ↔N i≠0) ∧
      (∃H,HEval w (fun i=>τ (N i)/τ 1) H≠0) ∧ ∀H,HEval w (fun i=>τ (N i)/τ 1) H=0 ↔ _
  simp only [map_one,div_one]
  refine ⟨ne,pureX,fun _=>one_ne_zero,fun i=>?_,?_,fun H=>(same H ▸ (mul_eq_zero.trans (or_iff_right pos))).trans (hit H)⟩
  · by_cases e:N i=0
    · simp [e]
    · rw [map_prod] at live
      have l:=Finset.prod_ne_zero_iff.mp live i (Finset.mem_univ _)
      simp [p,e] at l
      exact ⟨fun _=>e,fun _=>l⟩
  · obtain ⟨H,hH⟩:=nz
    exact ⟨H,by rw [same];exact mul_ne_zero pos hH⟩
end EAC.ResultI.Return14
end
