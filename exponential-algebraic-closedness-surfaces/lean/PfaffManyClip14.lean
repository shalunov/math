module
public import PfaffManyBank14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open Lift14
variable {I J:Type} {d m:ℕ}
def reindex (d m:ℕ) : Fin (d+m)→Fin ((d+1)+m) := Fin.addCases (fun i=>i.succ.castAdd m) (fun i=>i.natAdd (d+1))
def pad (p:ParamPoly I (d+m)) : ParamPoly (Option I) ((d+1)+m) := MvPolynomial.map (rename some).toRingHom (rename (reindex d m) p)
def boundedTests (P:J→ParamPoly I (d+m)) : Option J→ParamPoly (Option I) ((d+1)+m)
  | none=>rename (Fin.castAdd m) (normP (R:=MvPolynomial (Option I) ℝ) (d+1)-C (X (none:Option I)))
  | some i=>pad (d:=d) (m:=m) (P i)
theorem lift_take (e:Fin m→Bool) (j:Fin m→Fin d) (z:Space (d+1)) :
    lift e (fun i=>(j i).succ) z ∘ reindex d m=lift e j (Fin.tail z) := by
  funext i;cases i using Fin.addCases <;> simp [lift,reindex,Function.comp_def,Fin.tail]
theorem clip_iff (e:Fin m→Bool) (j:Fin m→Fin d) (P:J→ParamPoly I (d+m)) (q:I→ℝ) (r:ℝ) :
    Z e (fun i=>(j i).succ) (boundedTests P) (time q r)={z:Space (d+1)|norm2 z=r ∧ Fin.tail z∈Z e j P q} := by
  ext z
  let g:=lift e (fun i=>(j i).succ) z
  have n : readPoly (boundedTests P none) (time q r) g=norm2 z-r := by
    unfold readPoly;change eval g (specialise _ (rename _ _))=_ 
    rw [show specialise (time q r) (rename (Fin.castAdd m) (normP (R:=MvPolynomial (Option I) ℝ) (d+1)-C (X (none:Option I))))=rename (Fin.castAdd m) (specialise (time q r) _) from map_rename _ _ _,eval_rename]
    have sub:g ∘ Fin.castAdd m=z := by funext i;simp [g,lift,Function.comp_def]
    rw [sub];simp [normP,norm2,specialise,time]
  have test (i:J) : readPoly (boundedTests P (some i)) (time q r) g=readPoly (P i) q (lift e j (Fin.tail z)) := by
    unfold readPoly;change eval g (specialise (time q r) (MvPolynomial.map _ (rename (reindex d m) (P i))))=_
    rw [some_at];unfold specialise;rw [map_rename,eval_rename];rw [show g ∘ reindex d m=_ from lift_take e j z]
  change (∀i,readPoly (boundedTests P i) (time q r) g=0) ↔ norm2 z=r ∧ ∀i,readPoly (P i) q (lift e j (Fin.tail z))=0
  constructor
  · intro h;exact ⟨sub_eq_zero.mp (n ▸ h none),fun i=>(test i) ▸ h (some i)⟩
  rintro ⟨hn,hj⟩ (_|i)
  · rw [n,hn,sub_self]
  rw [test,hj]
def CompactCover (m:ℕ) := ∀ (I J:Type) [Fintype I] [Fintype J] (d:ℕ) (e:Fin m→Bool) (j:Fin m→Fin d)
    (P:J→ParamPoly I (d+m)), ∃K,∀q,IsCompact (Z e j P q)→PieceCover K (Z e j P q)
theorem all_closed (e:Fin m→Bool) (j:Fin m→Fin d) (P:J→ParamPoly I (d+m)) (q:I→ℝ) : IsClosed (Z e j P q) := by
  rw [show Z e j P q=⋂i,{x|readPoly (P i) q (lift e j x)=0} by ext x;simp [Z]]
  apply isClosed_iInter;intro i
  have hv : Continuous (lift e j) := by
    apply continuous_pi;intro k;cases k using Fin.addCases with
    | left i=>simpa only [lift,Fin.append_left] using (continuous_apply i : Continuous (fun x:Space d=>x i))
    | right i=>
      simp only [lift,Fin.append_right];cases e i
      · exact Real.continuous_arctan.comp (continuous_apply _)
      exact Real.continuous_exp.comp (continuous_apply _)
  exact isClosed_eq ((eval_cont (specialise q (P i))).comp hv) continuous_const
theorem unbound (h:CompactCover m) : EqualityCover m := by
  classical
  intro I J _ _ d e j P
  obtain ⟨K,cap⟩:=h _ _ (d+1) e (fun i=>(j i).succ) (boundedTests P)
  refine ⟨K,fun q=>cover_of_components ?_⟩
  intro s hs
  choose x mem comp using fun i:s=>hs i.val i.prop
  obtain ⟨r,larg⟩:=Finite.bddAbove_range (fun i:s=>norm2 (x i))
  let W:=Z e (fun i=>(j i).succ) (boundedTests P) (time q r)
  have eq : W={z:Space (d+1)|norm2 z=r ∧ Fin.tail z∈Z e j P q}:=clip_iff e j P q r
  have cp:IsCompact W := (norm_compact r).of_isClosed_subset (all_closed ..) (fun z hz=>(eq ▸ hz).1)
  let V:=Fin.tail '' W
  have cv:PieceCover K V:=pieces_image (cap _ cp) tail_cont.continuousOn
  have sub:V⊆Z e j P q:=by rintro z ⟨w,hw,rfl⟩;exact (eq ▸ hw).2
  apply components_bound cv sub s
  intro C hc;let i:s:=⟨C,hc⟩
  refine ⟨x i,?_,comp i⟩
  let t:=Real.sqrt (r-norm2 (x i))
  have ht:t^2=r-norm2 (x i) := Real.sq_sqrt (sub_nonneg.mpr (larg (mem_range_self i)))
  exact ⟨Fin.cons t (x i),eq.symm ▸ ⟨by rw [norm_cons,ht];ring,mem i⟩,rfl⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
