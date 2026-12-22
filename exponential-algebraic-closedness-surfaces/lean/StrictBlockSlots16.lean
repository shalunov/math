module
public import StrictBlockFraction16
@[expose] public section
noncomputable section
open Set MvPolynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {n k m:ℕ} {K:Type} [Field K] [Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
def selectRows (e:Fin k↪Fin n):Rows k n:=fun i=>(1:Rows n n) (e i)
theorem select_char (e:Fin k↪Fin n)(i:Fin k)(p:Point n):chi (selectRows e i) p.2=p.2 (e i):=congrFun (mon_one _) _
def extendRow (e:Fin m↪Fin n)(a:Row m):Row n:=a ᵥ* selectRows e
theorem extend_read (e:Fin m↪Fin n)(a:Row m)(j:Fin m):extendRow e a (e j)=a j:=by
  change (∑i,a i*(1:Rows n n) (e i) (e j))=_
  simp [Matrix.one_apply,e.injective.eq_iff]
theorem extend_inj (e:Fin m↪Fin n):Function.Injective (extendRow e):=by
  intro a b eq;funext i;simpa only [extend_read] using congrFun eq (e i)
theorem extend_supported (e:Fin m↪Fin n)(a:Row m):Supported (range e) (extendRow e a):=by
  intro j notin
  change (∑i,a i*(1:Rows n n) (e i) j)=0
  apply Finset.sum_eq_zero;intro i _;simp [Matrix.one_apply,show e i≠j from fun h=>notin ⟨i,h⟩]
def oldSlots (e:Fin k↪Fin n)(v:Coord n→ℂ):Fin n⊕Fin k→ℂ:=Sum.elim (fun i=>v (.inl i)) (fun i=>v (.inr (e i)))
def tRead (e:Fin k↪Fin n)(p:Point n):Fin n⊕Fin k→ℂ:=oldSlots e (coords p)
theorem generic_slots (hq:Generic V q)(hc:ClosedG V)(e:Fin k↪Fin n)(i:Fin n⊕Fin k):
    (slowTuple q (selectRows e) i:K)=q (fun p=>tRead e p i):=by
  rw [slowTuple_val hq hc];cases i with
  | inl i=>rfl
  | inr i=>exact congrArg q (funext (fun p=>select_char e i p))
theorem slots_polynomial (e:Fin k↪Fin n)(P:MvPolynomial (Fin n⊕Fin k) ℂ):
    Poly (fun v=>eval (oldSlots e v) P):=(poly_eval P).comp _ (fun i=>by cases i with | inl j=>exact .x _ | inr j=>exact .x _)
theorem slots_eval (hq:Generic V q)(hc:ClosedG V)(e:Fin k↪Fin n)(P:MvPolynomial (Fin n⊕Fin k) ℂ):
    q (fun p=>eval (tRead e p) P)=(aeval (slowTuple q (selectRows e)) P:totalField q):=by
  rw [q_eval]
  change _=(totalField q).val (aeval (slowTuple q (selectRows e)) P)
  rw [←AlgHom.comp_apply,comp_aeval];simp only [←generic_slots hq hc e];rfl

theorem clear_tuple_coefficients {ι J:Type} [Fintype J] (z:ι→K)
    (f:J→IntermediateField.adjoin ℂ (range z)):
    ∃d:K,d≠0 ∧∃c:J→MvPolynomial ι ℂ,∀i,aeval z (c i)=d*(f i:K):=by
  let A:=Algebra.adjoin ℂ (range z)
  have each (i:J):∃s:A,s≠0 ∧ (s:K)*(f i:K)∈A:=by
    by_cases h:(f i:K)=0
    · exact ⟨1,one_ne_zero,by simp [h]⟩
    obtain ⟨r,hr,s,hs,he⟩:=IntermediateField.mem_adjoin_iff_div.mp (f i).property
    have ne:s≠0:=fun e=>h (by rw [he,e,div_zero])
    exact ⟨⟨s,hs⟩,fun e=>ne (congrArg Subtype.val e),by change s*(f i:K)∈A;rw [he,mul_div_cancel₀ _ ne];exact hr⟩
  choose s nz sm using each
  let d:A:=∏i,s i
  have good (i:J):(d:K)*(f i:K)∈A:=by
    obtain ⟨v,e⟩:=Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    change ((∏i,s i):A).val*(f i:K)∈A;rw [e,Subalgebra.coe_mul,mul_right_comm];exact A.mul_mem (sm i) v.property
  have repr (i:J):∃c:MvPolynomial ι ℂ,aeval z c=(d:K)*(f i:K):=by
    have h:=good i;change _∈Algebra.adjoin ℂ (range z) at h
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose c ec using repr
  exact ⟨d,fun h=>Finset.prod_ne_zero_iff.mpr (fun i _=>nz i) (Subtype.ext h : d=0),c,ec⟩
end EAC.ResultI.Weighted15.Block16
end
