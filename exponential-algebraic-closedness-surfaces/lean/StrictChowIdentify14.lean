module
public import StrictChowCandidate14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {R S σ : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype σ] {D : ℕ}

theorem candidate_identifies (g : R→ₐ[ℂ]S) (x : BoxSlot σ D→S) (τ : R→ₐ[ℂ]ℂ)
    (F:MvPolynomial σ ℂ) (gen : boundedGenerator g x τ F) (k : Fin (D+1)) (i : BoxSlot σ D)
    (c : BoxSlot σ D→ℂ) (valid : candidate g x k.val i τ c)
    (unique : ∀b,candidate g x k.val i τ b → b=c) :
    ∃u:ℂ,u≠0 ∧ pack c=C u*F := by
  let P:=pack c
  have pi : P.coeff i.val=1 := (pack_at c i).trans valid.2.1
  have np : P≠0 := fun e=>zero_ne_one ((show (0:MvPolynomial σ ℂ).coeff i.val=0 from rfl) ▸ (e ▸ pi))
  have div : F∣P := (gen.2.2 c).mp valid.1
  have pk : P.totalDegree≤k.val := (allowed_iff _ _).mp valid.2.2
  have fk : F.totalDegree≤k.val := (totalDegree_le_of_dvd_of_isDomain div np).trans pk
  have pick (V : MvPolynomial σ ℂ) (bd:V.totalDegree≤k.val) (h : F∣V) (one:V.coeff i.val=1) : V=P := by
    let v:=rowOf V D
    have ev : pack v=V := pack_row V (bd.trans (Nat.le_of_lt_succ k.isLt))
    have ok : candidate g x k.val i τ v := ⟨(gen.2.2 v).mpr (ev ▸ h),one,(allowed_iff _ _).mpr (ev ▸ bd)⟩
    exact ev.symm.trans (congrArg pack (unique v ok))
  have fi : F.coeff i.val≠0 := by
    intro zero
    have e:=pick (P+F) ((totalDegree_add _ _).trans (max_le pk fk)) (dvd_add div dvd_rfl)
      (by simpa [MvPolynomial.coeff_add,pi,zero])
    exact gen.1 ((add_eq_left.mp e))
  let u:ℂ:=(F.coeff i.val)⁻¹
  have bd : (C u*F).totalDegree≤k.val :=
    (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using fk)
  exact ⟨u,inv_ne_zero fi,(pick _ bd (dvd_mul_left F _) (by rw [coeff_C_mul]; exact inv_mul_cancel₀ fi)).symm⟩

/-- The polynomial evaluated by each coefficient row agrees with the exact linear function bank
at the original places, so no numerical approximation enters the chosen Chow coefficients. -/
def observedMonomial (z : σ→S) (s : BoxSlot σ D) : S := ∏j,z j ^ s.val j

theorem observed_eval (c:BoxSlot σ D→ℂ) (z:σ→S) (τ:S→ₐ[ℂ]ℂ) :
    eval (fun j=>τ (z j)) (pack c)=∑s,c s*τ (observedMonomial z s) := by
  unfold pack observedMonomial
  simp only [map_sum,eval_monomial,map_prod,map_pow]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
end EAC.ResultI.Return14
end
