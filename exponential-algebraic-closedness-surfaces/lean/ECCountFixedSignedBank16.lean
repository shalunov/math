module
public import ECCountPhysicalWidth16
public import WeightedHeldPhysicalRead16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Block16 StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {n k b m:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
def bothRows (A:Rows k n):Rows (k+k) n:=Fin.append A (-A)
def evalRaw (H:Rows b n)(z:Vec 3)(x:Vec n)(p:MvPolynomial (RawVars 3 n b) ℂ):ℂ:=
  MvPolynomial.eval (Sum.elim z (Sum.elim x (fun i=>Complex.exp (lin (H i) x)))) p
def encOn (H:Rows b n)(g:Vec 3→Vec n→ℂ):Prop:=∃p:MvPolynomial (RawVars 3 n b) ℂ,∀z x,evalRaw H z x p=g z x
namespace encOn
variable {H:Rows b n}{g g':Vec 3→Vec n→ℂ}
theorem const (c:ℂ):encOn H (fun _ _=>c):=⟨C c,by intros;simp [evalRaw]⟩
theorem par (i:Fin 3):encOn H (fun z _=>z i):=⟨X (.inl i),by intros;simp [evalRaw]⟩
theorem original (i:Fin n):encOn H (fun _ x=>x i):=⟨X (.inr (.inl i)),by intros;simp [evalRaw]⟩
theorem expon (i:Fin b):encOn H (fun _ x=>Complex.exp (lin (H i) x)):=⟨X (.inr (.inr i)),by intros;simp [evalRaw]⟩
theorem plus (u:encOn H g)(v:encOn H g'):encOn H (fun z x=>g z x+g' z x):=by
  obtain ⟨p,hp⟩:=u;obtain ⟨q,hq⟩:=v;exact ⟨p+q,by intros;exact (map_add ..).trans (congrArg₂ _ (hp ..) (hq ..))⟩
theorem times (u:encOn H g)(v:encOn H g'):encOn H (fun z x=>g z x*g' z x):=by
  obtain ⟨p,hp⟩:=u;obtain ⟨q,hq⟩:=v;exact ⟨p*q,by intros;exact (map_mul ..).trans (congrArg₂ _ (hp ..) (hq ..))⟩
theorem power (u:encOn H g)(a:ℕ):encOn H (fun z x=>(g z x)^a):=by
  obtain ⟨p,hp⟩:=u;exact ⟨p^a,by intros;exact (map_pow ..).trans (congrArg (·^a) (hp ..))⟩
theorem sum {ι:Type*}(s:Finset ι)(v:ι→Vec 3→Vec n→ℂ)(E:∀i∈s,encOn H (v i)):
    encOn H (fun z x=>∑i∈s,v i z x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using const (H:=H) 0
  | insert i s ni ih=>simpa only [Finset.sum_insert ni] using (E i (by simp)).plus (ih (fun j hj=>E j (by simp [hj])))
theorem prod {ι:Type*}(s:Finset ι)(v:ι→Vec 3→Vec n→ℂ)(E:∀i∈s,encOn H (v i)):
    encOn H (fun z x=>∏i∈s,v i z x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using const (H:=H) 1
  | insert i s ni ih=>simpa only [Finset.prod_insert ni] using (E i (by simp)).times (ih (fun j hj=>E j (by simp [hj])))
theorem mv {ι:Type*}(S:ι→Vec 3→Vec n→ℂ)(e:∀i,encOn H (S i))(p:MvPolynomial ι ℂ):
    encOn H (fun z x=>MvPolynomial.eval (fun i=>S i z x) p):=by
  induction p using MvPolynomial.induction_on with
  | C c=>simpa using const (H:=H) c
  | add p q hp hq=>simpa using hp.plus hq
  | mul_X p j hp=>simpa only [map_mul,MvPolynomial.eval_X] using hp.times (e j)
theorem rowArg (a:Row n):encOn H (fun _ x=>lin a x):=by
  apply sum Finset.univ (fun i _ x=>(a i:ℂ)*x i);intro i _;exact (const _).times (original i)
theorem linear_char (A:Rows k n)(covered:∀i,∃j j':Fin b,H j=A i ∧ H j'=-(A i))(a:Row k):
    encOn H (fun _ x=>chi a (monMap A (expo x))):=by
  apply prod Finset.univ (fun i _ x=>(chi (A i) (expo x))^(a i))
  intro i _
  obtain ⟨j,j',pos,neg⟩:=covered i
  simp only [chi_expo]
  cases v:a i with
  | ofNat d=>simpa only [Int.ofNat_eq_natCast,zpow_natCast,pos] using (expon (H:=H) j).power d
  | negSucc d=>
    have negval(x:Vec n):lin (H j') x= -lin (A i) x:=by rw [neg];simp [lin,Finset.sum_neg_distrib]
    simpa [negval,Complex.exp_neg,zpow_negSucc] using (expon (H:=H) j').power (d+1)
theorem covered_old (A:Rows k n)(i:Fin k):∃j l:Fin (k+k),bothRows A j=A i∧bothRows A l=-(A i):=by
  refine ⟨Fin.castAdd k i,Fin.natAdd k i,Fin.append_left ..,?_⟩;exact Fin.append_right ..
end encOn
end EAC.ResultI.Weighted15.Divisor16
end
