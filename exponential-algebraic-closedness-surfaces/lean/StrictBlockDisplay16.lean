module
public import StrictBlockSlots16
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {n k m:ℕ} {K:Type} [Field K] [Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

/-- Exact support, coefficient, and ground field of the displayed relation. -/
structure FaithfulDisplay (V:Set (Point n))(q:(Point n→ℂ)→ₐ[ℂ]K)(s:Fin k↪Fin n)(e:Fin m↪Fin n)
    (F:LaurentRing (slowField q (selectRows s)) m) where
  data:BlockEquation V (range e) (range s)
  labels:Fin data.m ≃ ↥F.coeff.support
  support_eq:∀i,data.row i=extendRow e (labels i).val
  common:∃d:totalField q,d≠0 ∧∀i,q (fun x=>data.c i (coords x))=(totalField q).val (d*(F.coeff (labels i).val:totalField q))

theorem display_genuine_block (hc:ClosedG V)(hq:Generic V q)(s:Fin k↪Fin n)(e:Fin m↪Fin n)
    (F:LaurentRing (slowField q (selectRows s)) m)
    (zero:relativeEval hq hc (selectRows s) (selectRows e) F=0):Nonempty (FaithfulDisplay V q s e F):=by
  let J:=↥F.coeff.support
  let idx:Fin (Fintype.card J) ≃ J:=(Fintype.equivFin J).symm
  let f (i:Fin (Fintype.card J)):=F.coeff (idx i).val
  let r:Rows (Fintype.card J) n:=fun i=>extendRow e (idx i).val
  obtain ⟨d,dn,E,read⟩:=clear_tuple_coefficients (slowTuple q (selectRows s)) f
  let c (i:Fin (Fintype.card J)) (v:Coord n→ℂ):=MvPolynomial.eval (oldSlots s v) (E i)
  have eqc i:q (fun p=>c i (coords p))=(totalField q).val (d*(f i:totalField q)):=(slots_eval hq hc s (E i)).trans (congrArg Subtype.val (read i))
  have ne i:f i≠0:=Finsupp.mem_support_iff.mp (idx i).property
  have raw (t:Row m):genericMon q (extendRow e t)=∏j,(genericMon q (selectRows e j))^(t j):=genericMon_comp hq hc (selectRows e) (fun _:Fin 1=>t) 0
  have base:∑i:Fin (Fintype.card J),(f i:totalField q)*genericMon q (r i)=0:=by
    change AddMonoidAlgebra.lift _ _ _ _ F=0 at zero
    rw [lift_apply'] at zero
    change ∑t∈F.coeff.support, ((F.coeff t):totalField q)*(∏j,(genericMon q (selectRows e j))^(t j))=0 at zero
    exact (idx.sum_comp (fun t:J=>(F.coeff t.val:totalField q)*genericMon q (extendRow e t.val))).trans ((Finset.sum_coe_sort F.coeff.support (fun t=>(F.coeff t:totalField q)*genericMon q (extendRow e t))).trans (by simpa only [raw] using zero))
  have qz:q (fun p=>∑i,c i (coords p)*chi (r i) p.2)=0:=by
    have funsum:(fun p:Point n=>∑i,c i (coords p)*chi (r i) p.2)=∑i,(fun p=>c i (coords p))*(fun p=>chi (r i) p.2):=by funext p;simp
    rw [funsum,map_sum];simp only [map_mul,eqc,←genericMon_val hq hc]
    change ∑i,(totalField q).val (d*(f i:totalField q))*(totalField q).val (genericMon q (r i))=0
    rw [←map_zero (totalField q).val];simp_rw [←map_mul,mul_assoc];rw [←map_sum,←Finset.mul_sum,base,mul_zero]
  let D:BlockEquation V (range e) (range s):={
    m:=Fintype.card J,row:=r,distinct:= (extend_inj e).comp (Subtype.val_injective.comp idx.injective)
    supp:= fun i=>extend_supported e _
    c:=c,poly:=fun i=>slots_polynomial s (E i)
    dependsOn:=by
      intro i p t a b;apply congrArg (fun w=>MvPolynomial.eval w (E i));funext j;cases j with
      | inl j=>exact congrFun a j
      | inr j=>exact b _ ⟨j,rfl⟩
    nonzero:=by
      intro i;by_contra! no
      have z:=(eqc i).symm.trans (hq.1 _ no)
      exact mul_ne_zero dn (show (f i:totalField q)≠0 from fun h=>ne i (Subtype.ext h)) (Subtype.ext z)
    equation:=generic_sum_chi hc hq r c (fun i=>slots_polynomial s (E i)) qz}
  exact ⟨⟨D,idx,fun _=>rfl,d,dn,eqc⟩⟩
end EAC.ResultI.Weighted15.Block16
end
