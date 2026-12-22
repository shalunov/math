module
public import ECCountDepthClipNet16
public import WeightedSingularPitch16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
open EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Uniform Phase15 Divisor16 EACJensen16 EACJensen16.Raw16
variable {k:ℕ}
def planeHome:Plane ≃ₜ CR 2 where
  toFun y:=encode (pairVec y)
  invFun z:=(decode z 0,decode z 1)
  left_inv y:=by simp only [decoded];rfl
  right_inv z:=by
    change encode (pairVec (decode z 0,decode z 1))=z
    rw [show pairVec (decode z 0,decode z 1)=decode z by funext j;fin_cases j <;> rfl,encoded_decode]
  continuous_toFun:=encode_cont.comp (by apply continuous_pi;intro j;fin_cases j <;> first | exact continuous_fst | exact continuous_snd)
  continuous_invFun:=((continuous_apply 0).comp code_cont).prodMk ((continuous_apply 1).comp code_cont)
theorem plane_diff (x:Plane):DifferentiableAt ℝ planeHome x:=by
  apply differentiableAt_pi.mpr;intro i;cases i using Fin.addCases with
  | left i=>change DifferentiableAt ℝ (fun u=> (encode (pairVec u)) (Fin.castAdd 2 i)) x
            simp only [encode,Fin.append_left];fin_cases i <;> first | exact Complex.reCLM.differentiableAt.comp _ differentiableAt_fst | exact Complex.reCLM.differentiableAt.comp _ differentiableAt_snd
  | right i=>change DifferentiableAt ℝ (fun u=> (encode (pairVec u)) (Fin.natAdd 2 i)) x
             simp only [encode,Fin.append_right];fin_cases i <;> first | exact Complex.imCLM.differentiableAt.comp _ differentiableAt_fst | exact Complex.imCLM.differentiableAt.comp _ differentiableAt_snd
abbrev DataSlots (k:ℕ):=Space ((k+1+(k+1))+1)
def pack (q:Vec k)(t:ℂ)(threshold:ℝ):DataSlots k:=Fin.cons threshold (encode (Fin.cons t q))
def slotParam (P:DataSlots k):Vec (k+1):=decode (Fin.tail P)
def physGraph (R:CR ((k+1)+1)→CR 3→Prop)(P:DataSlots k)(u:CR 2)(s:ℂ):Prop:=
    R (encode (Fin.cons s (slotParam P))) (encode (vecClock (slotParam P 0,planeHome.symm u)))
inductive TestKind | root | level | above
def sample (K:TestKind)(a:ℝ)(z:ℂ):Prop:=match K with
  | .root=>True | .level=>Complex.normSq z=a | .above=>a<Complex.normSq z
def sampled (K:TestKind)(R:CR ((k+1)+1)→CR 3→Prop)(P:DataSlots k)(u:CR 2):Prop:=
  ∃s:Vec 1,physGraph R P u (s 0) ∧ sample K (P 0) (s 0)
theorem sample_coded (K:TestKind){R:CR ((k+1)+1)→CR 3→Prop}(code:codedFibres R):
    codedFibres (sampled K R):=by
  intro α U q z hq hz
  apply complex_ex
  let Y:=extra U 1
  have g:Expr true Y (fun x=>x.2.1 0):=.var (.inr ⟨.inl 0,rfl⟩)
  have qa(i):Expr true Y (fun x=>slotParam (q x.1) i):=ec_old (code_form (fun j=>hq j.succ) i) _
  have za(i):Expr true Y (fun x=>decode (z x.1) i):=ec_old (code_form hz i) _
  apply Form.conj
  · apply code
    · apply encode_form;intro j;cases j using Fin.cases with | zero=>exact g | succ j=>exact qa _
    · apply encode_form;intro j;fin_cases j <;> first | exact qa 0 | exact za 0 | exact za 1
  · have hs:Local.Term Y (fun x=>Complex.normSq (x.2.1 0)):=by
      simpa only [Local.Term,Complex.normSq_apply,Complex.ofReal_add,Complex.ofReal_mul] using
        (g.re.mul g.re).add ((im_form g).mul (im_form g))
    have qt:=ec_old (hq 0) 1
    cases K with
    | root=>exact (Form.eq g g).congr (fun _=>by simp [sample])
    | level=>exact Local.eq hs qt
    | above=>exact Local.lt qt hs
def frontierCode (R:CR ((k+1)+1)→CR 3→Prop):DataSlots k→CR 2→Prop:=
  cutCode (sampled .level R) (sampled .above R) (fun q u=>¬sampled .root R q u)
theorem frontier_coded {R:CR ((k+1)+1)→CR 3→Prop}(c:codedFibres R):codedFibres (frontierCode R):=
  cut_coded (sample_coded .level c) (sample_coded .above c) (fun q v=>((sample_coded .root c) q v).neg)
end EAC.ResultI.Weighted15.BoundaryNet
end
