module
public import ECCountGeneratorSupport16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {k:ℕ}
theorem generator_display (hc:ClosedG V)(hq:Generic V q)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1)
    (s:Fin k↪Fin n)(C:Rows m n)(bank:Set (Fin n))(ci:Function.Injective (fun t:Row m=>t ᵥ* C))
    (inside:∀t:Row m,Supported bank (t ᵥ* C))(F:LaurentRing (slowField q (selectRows s*U)) m)
    (zero:relativeEval hq hc (selectRows s*U) (C*U) F=0)
    (P:PhysicalGenerator hq hc (selectRows s*U) (C*U) F):
    ∃Z:DisplayUnder V q U s C bank F,∀p:Point n,Torus p.2→
      blockRead Z.data (pairMap U p)=physicalCut (selectRows s*U) (C*U) P.eqn p:=by
  let J:=↥F.coeff.support
  let idx:Fin (Fintype.card J) ≃ J:=(Fintype.equivFin J).symm
  let f (i:Fin (Fintype.card J)):=F.coeff (idx i).val
  let r:Rows (Fintype.card J) n:=fun i=>(idx i).val ᵥ* C
  let d:=P.mul.val
  have dn:d≠0:=fun h=>P.mul_ne (Subtype.ext h)
  let E(i:Fin (Fintype.card J)):=slotPoly (selectRows s*U) (P.eqn.coeff (idx i).val)
  have read(i):MvPolynomial.aeval (slowTuple q (selectRows s*U)) (E i)=d*(f i:totalField q):=
    (slot_poly _ _).choose_spec.trans (P.coeff_eq _)
  let c (i:Fin (Fintype.card J)) (v:Coord n→ℂ):=MvPolynomial.eval (unSlots H s v) (E i)
  have eqc i:inCoords q U (fun p=>c i (coords p))=(totalField q).val (d*(f i:totalField q)):=(unSlots_read hq hc U H lt s (E i)).trans (congrArg Subtype.val (read i))
  have ne i:f i≠0:=Finsupp.mem_support_iff.mp (idx i).property
  have raw (t:Row m):genericMon q ((t ᵥ* C) ᵥ* U)=∏j,(genericMon q ((C*U) j))^(t j):=by
    rw [Matrix.vecMul_vecMul];exact genericMon_comp hq hc (C*U) (fun _:Fin 1=>t) 0
  have base:∑i:Fin (Fintype.card J),(f i:totalField q)*genericMon q (r i ᵥ* U)=0:=by
    change AddMonoidAlgebra.lift _ _ _ _ F=0 at zero
    rw [lift_apply'] at zero
    change ∑t∈F.coeff.support, ((F.coeff t):totalField q)*(∏j,(genericMon q ((C*U) j))^(t j))=0 at zero
    exact (idx.sum_comp (fun t:J=>(F.coeff t.val:totalField q)*genericMon q ((t.val ᵥ* C) ᵥ* U))).trans ((Finset.sum_coe_sort F.coeff.support (fun t=>(F.coeff t:totalField q)*genericMon q ((t ᵥ* C) ᵥ* U))).trans (by simpa only [raw] using zero))
  have char i:inCoords q U (fun p=>chi (r i) p.2)=(genericMon q (r i ᵥ* U):K):=by
    rw [genericMon_val hq hc];apply q_zero hq;intro p hp
    exact (congrFun (mon_comp (fun _:Fin 1=>r i) U (hc.1 p hp)) 0).symm
  have qz:inCoords q U (fun p=>∑i,c i (coords p)*chi (r i) p.2)=0:=by
    have funsum:(fun p:Point n=>∑i,c i (coords p)*chi (r i) p.2)=∑i,(fun p=>c i (coords p))*(fun p=>chi (r i) p.2):=by funext p;simp
    rw [funsum,map_sum];simp only [map_mul,eqc,char]
    change ∑i,(totalField q).val (d*(f i:totalField q))*(totalField q).val (genericMon q (r i ᵥ* U))=0
    rw [←map_zero (totalField q).val];simp_rw [←map_mul,mul_assoc];rw [←map_sum,←Finset.mul_sum,base,mul_zero]
  have hg:=adapted_generic hq hc U
  let Z:BlockEquation (pairMap U '' V) bank (range s):={
    m:=Fintype.card J,row:=r,distinct:=ci.comp (Subtype.val_injective.comp idx.injective)
    supp:=fun i=>inside _
    c:=c,poly:=fun i=>unSlots_poly H s (E i)
    dependsOn:=by
      intro i p t a b;apply congrArg (fun w=>MvPolynomial.eval w (E i));funext j;cases j with
      | inl j=>exact congrArg (lin (H j)) a
      | inr j=>exact b _ ⟨j,rfl⟩
    nonzero:=by
      intro i;by_contra! no
      have z:=(eqc i).symm.trans (hg.1 _ no)
      exact mul_ne_zero dn (show (f i:totalField q)≠0 from fun h=>ne i (Subtype.ext h)) (Subtype.ext z)
    equation:=generic_sum_chi (adapted_closed hc U H rt lt) hg r c (fun i=>unSlots_poly H s (E i)) qz}
  refine ⟨⟨Z,idx,fun _=>rfl,d,dn,eqc⟩,?_⟩
  intro p tp
  unfold blockRead
  change (∑i,c i (coords (pairMap U p))*chi (r i) (pairMap U p).2)=_
  have ee(i):c i (coords (pairMap U p))=MvPolynomial.eval (EAC.joint (selectRows s*U) p) (E i):=by
    change MvPolynomial.eval (unSlots H s (coords (pairMap U p))) _=_
    rw [funext (slot_back U H lt s p tp)]
  simp only [ee,r,char_adapt U C p tp]
  let a(t:Row m):ℂ:=MvPolynomial.eval (EAC.joint (selectRows s*U) p) (slotPoly _ (P.eqn.coeff t))*chi t (monMap (C*U) p.2)
  change (∑i,a (idx i).val)=∑t∈P.eqn.coeff.support,a t
  rw [P.support_eq]
  exact (idx.sum_comp (fun i:J=>a i.val)).trans (Finset.sum_coe_sort F.coeff.support a)
end EAC.ResultI.Weighted15.Block16
end

