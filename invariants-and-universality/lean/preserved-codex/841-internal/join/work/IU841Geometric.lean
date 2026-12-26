import IU841Quota

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {L J : M}
open Data (pieces rect)
def sectionPiece (d : Data M) (f J n y i b : M) :=
  ∃ a, pieces f J n i a ∧ spec b (fun x => E x d.C ∧ rect a x y)

theorem sectionPieceDef (d : Data M) (f J n y : M) :
    Binary (sectionPiece d f J n y) := by
  intro α i b hi hb
  apply Form.ex
  apply Form.both
  · apply Form.ex
    apply Form.ex
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _)
      (Form.liftV (Form.liftV (Form.liftV (Form.liftV hi)))) (Form.varAt _))
      (Form.both (Form.opDef (Form.param _)
        (Form.liftV (Form.liftV (Form.liftV (Form.liftV hi)))) (Form.varAt _))
        (Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
          (Form.apDef (Form.varAt _) (Form.varAt _) (Form.varAt _))))
  · apply Form.all
    exact Form.equiv (Form.mem (Form.varAt _) (Form.liftV (Form.liftV hb)))
      (Form.both (Form.mem (Form.varAt _) (Form.param _))
        (Form.rectDef (Form.varAt _) (Form.varAt _) (Form.param _)))

theorem geometric (h : d.Inputs K) (hl : d.fair L) (J : M) : d.geometric L J := by
  intro f n y nn _ _ total prop
  obtain ⟨g,hg,eg⟩ := collect h.zf d.w (IU842.allY d.C)
    (sectionPiece d f J n y) (sectionPieceDef d f J n y) (by
      intro i hi
      obtain ⟨a,pa,ua⟩ := total i hi
      obtain ⟨_,_,_,_,_,_,_,⟨b,hb,_⟩,_⟩ := prop _ _ pa
      refine ⟨b,⟨a,pa,hb⟩,?_⟩
      rintro c ⟨t,pt,hc⟩
      obtain rfl := ua t pt
      exact h.zf.unique hc hb) (by
      rintro i b _ ⟨_,_,eb⟩
      exact fun _ t => ((eb _).mp t).1)
  have z := zf842 h.zf
  have F := z.fullField d.C
  obtain ⟨u,uc,un⟩ := F.unions g (fn842.mpr hg)
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lm := (c.law h F).mp hl.1.1
  let N : NatI h.zf := ⟨n,nn⟩
  have bound := geometricCut h lm (fn842.mpr hg) N un (by
    intro i b ib
    obtain ⟨_,a,pa,ba⟩ := (eg _ _).mp ib
    obtain ⟨_,j,k,nij,sjk,v,e,⟨b',ba',bv⟩,ep,ve⟩ := prop _ _ pa
    obtain rfl := h.zf.unique ba' ba
    have eq := addUnique h.zf nij (addVal h.zf N i)
    subst j
    have eq' := h.zf.unique sjk (N+i).step
    subst k
    exact (matchOrder h (cutMassAt h c lm bv) (epsMatch h (N+i).next ep)).mp ve)
  obtain ⟨v,⟨_,uv⟩,_⟩ := hl.1.1.1.2 u uc
  obtain ⟨e,me,_⟩ := matchBack h (grid h N 1).ok
  refine ⟨v,e,⟨u,?_,uv⟩,epsGrid h N me,(matchOrder h (cutMassAt h c lm uv) me).mpr bound⟩
  intro x
  constructor
  · intro xu
    obtain ⟨i,b,_,ib,xb⟩ := (un _).mp xu
    obtain ⟨_,a,pa,ba⟩ := (eg _ _).mp ib
    exact ⟨uc x xu,i,a,pa,((ba _).mp xb).2⟩
  · rintro ⟨xc,i,a,pa,rect⟩
    obtain ⟨_,_,_,nij,_⟩ := prop _ _ pa
    obtain ⟨b,⟨_,ib⟩,_⟩ := hg.2 i nij.2.1
    obtain ⟨_,t,pt,bt⟩ := (eg _ _).mp ib
    obtain rfl := (total i nij.2.1).unique pt pa
    exact (un _).mpr ⟨i,b,nij.2.1,ib,(bt _).mpr ⟨xc,rect⟩⟩

theorem budgets (h : d.Inputs K) (hl : d.fair L) :
    ∃ J, d.shift J ∧ d.geometric L J := by
  obtain ⟨J,hj⟩ := shift h.zf
  exact ⟨J,hj,geometric h hl J⟩
end
end IU841.Link
