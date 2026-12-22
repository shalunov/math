module
public import TangentEnvelope14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open Pair14
variable {S I J:Type} {n:ℕ}
theorem circuit_poly (p:ParamPoly I n) (q:S→I→ℝ) {z:S→ℝ→Space n}
    (hz:∀i,(circuitRing S).test (fun v:S×ℝ=>z v.1 v.2 i)) :
    (circuitRing S).test (fun v:S×ℝ=>readPoly p (q v.1) (z v.1 v.2)) := by
  induction p using MvPolynomial.induction_on with
  | C c=>exact ⟨.var (some (fun s=>eval (q s) c)),by intros;simp [readPoly,specialise,Circuit.run,Circuit.eval]⟩
  | add p r hp hr=>simpa only [readPoly,map_add] using (circuitRing S).add hp hr
  | mul_X p i hp=>simpa only [readPoly,specialise,map_mul,map_X,eval_X] using (circuitRing S).mul hp (hz i)
theorem end_zeros (e:Bool) (a b:ParamPoly I 2) : ∃K:ℕ,∀q c h,
    readPoly b q ![0,c]-value e (readPoly a q ![0,c])≠h →
    Size (fun x=>readPoly b q ![x,c]-value e (readPoly a q ![x,c])=h) K := by
  let P:=(I→ℝ)×ℝ×ℝ
  let v := fun (s:P) (t:ℝ)=>(![t,s.2.1]:Space 2)
  have hz (i:Fin 2) : (circuitRing P).test (fun z:P×ℝ=>v z.1 z.2 i) := by
    fin_cases i
    · exact ⟨.var none,fun _ _=>rfl⟩
    exact ⟨.var (some (fun z:P=>z.2.1)),fun _ _=>rfl⟩
  obtain ⟨A,ha⟩:=circuit_poly a Prod.fst hz
  obtain ⟨B,hb⟩:=circuit_poly b Prod.fst hz
  let f:Circuit.Code P:=.bin .sub (.bin .sub B (.unary e A)) (.var (some (fun s:P=>s.2.2)))
  obtain ⟨K,H⟩:=f.uniform
  have eq (s:P) (t:ℝ) : f.run s t = readPoly b s.1 (v s t)-value e (readPoly a s.1 (v s t))-s.2.2 := by
    change B.run s t-value e (A.run s t)-s.2.2=_
    rw [←ha s t,←hb s t]
  refine ⟨K,fun q c h ne s hs=>H (q,c,h) ⟨0,?_⟩ s (fun t ht=>?_)⟩
  · rw [eq];exact sub_ne_zero.mpr ne
  change f.run (q,c,h) t=0
  rw [eq];exact sub_eq_zero.mpr (hs t ht)
def endEval [Fintype J] (j:J) (t:ℝ) : (J→ℝ×ℝ)→L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j))+
    t • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j))
theorem end_generic [Fintype J] (e:J→Bool) (a b:J→ParamPoly I 2) :
    ∃K:ℕ,∀q c,∃V:Set (J→ℝ×ℝ),IsOpen V ∧ Dense V ∧
    ∀v∈V,∀j,Size (fun x=>meet e a b q v j ![x,c]) K := by
  classical
  choose k hk using fun j=>end_zeros (e j) (a j) (b j)
  refine ⟨∑j,k j,fun q c=>?_⟩
  let E (j:J) := endEval j c
  have sur (j:J) : Function.Surjective (E j) := by
    intro y;exact ⟨fun _=>(y,0),by simp [E,endEval]⟩
  let R j:=(E j) ⁻¹' ({val e a b q j ![0,c]}:Set ℝ)ᶜ
  let V:=⋂j,R j
  have op (j:J) : IsOpen (R j) := isClosed_singleton.isOpen_compl.preimage (E j).continuous
  have dn (j:J) : Dense (R j) := (dense_compl_singleton _).preimage ((E j).isOpenMap (sur j))
  refine ⟨V,isOpen_iInter_of_finite op,dense_of_mem_residual ?_,?_⟩
  · simp only [V,Filter.iInter_mem];exact fun j=>residual_of_dense_open (op j) (dn j)
  intro v hv j
  have ne : (E j) v ≠ val e a b q j ![0,c] := mem_iInter.mp hv j
  have cn := hk j q c ((v j).1+(v j).2*c) (by
    change val e a b q j ![0,c]≠_;simpa [E,endEval,mul_comm] using ne.symm)
  exact cn.mono (Finset.single_le_sum (f:=k) (by simp) (Finset.mem_univ j))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
