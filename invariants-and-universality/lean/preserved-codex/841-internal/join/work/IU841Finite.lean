import IU841RatioLaw
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

theorem normalize (h : d.Inputs K) (P : M) (lp : d.finite P) (pp : d.positive P) :
    ∃ τ n B, d.prob d.Y τ ∧ d.ac P τ ∧ d.N n ∧ d.finite B ∧
      d.shrunk n τ B ∧ below B P := by
  have z := zf842 h.zf
  have N := allNamed h.zf d.Y
  have F := z.fullField d.Y
  obtain ⟨m,cm⟩ := toCuts h N lp.1
  have lm := (cm.law h F).mp lp
  have pm := lt_of_le_of_ne (Mass.nn _) (Ne.symm ((positiveIff h cm lm).mp pp))
  obtain ⟨v,pv,ev⟩ := ratioLaw h.zf lm pm
  obtain ⟨τ,cv⟩ := fromCuts h N pv.1.1
  obtain ⟨i,si⟩ := ratioSmall h pm
  obtain ⟨b,lb,_⟩ := z.lawPortionExists pv.1 (denomPos h i)
  obtain ⟨B,cb⟩ := fromCuts h N lb.1.1
  refine ⟨τ,i.val,B,(cv.prob h F).mpr pv,?_,i.nat,(cb.law h F).mpr lb.1,
    portionShift h i cv cb pv.1 lb,?_⟩
  · intro a az
    have ay := (apTyped cm.code.1 az).1
    have e : IU842.mass z m a = 0 := Mass.ext (z.valMass lm (cm.forward h az (matchZero h)))
    have av := z.atMass pv.1 ay
    rw [ev _ ay,e,ratioZero (h := h.zf)] at av
    exact cv.backward h av (matchZero h)
  · intro a x y ax ay
    have ad := (apTyped cb.code.1 ax).1
    apply (matchOrder h (cutMassAt h cb lb.1 ax) (cutMassAt h cm lm ay)).mpr
    rw [((z.lawPortionIff pv.1 (denomPos h i)).mp lb).2 _ ad,ev _ ad]
    exact si _

theorem finiteOps (h : d.Inputs K) : d.FiniteOps :=
  ⟨restrict h,subtract h,normalize h,scaleRep h,scaleMono h,addRep h,sameMass h,
    sumMono h,cancel h,fun _ => numZero h⟩

end
end IU841.Link
