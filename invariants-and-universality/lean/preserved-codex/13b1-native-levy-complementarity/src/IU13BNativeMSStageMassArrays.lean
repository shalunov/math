import IU13BNativeMSStageFields

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem sorted_stage_arrays_with_mass {k J V S O C F : M.obj}
    (mJ : M.Map J M.omega V) (fm : M.Map F M.omega C)
    (pack : ∀ n, M.mem n M.omega → PackStage M k M.omega J (M.app S n) (M.app O n) (M.app F n))
    (power : ∀ i, M.mem i M.omega → PowerScope M i k (M.app J i) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t i k) ∧ PowerFilter M X (M.app J i)) :
    ∃ VX VY VP VN L X Y P N, M.Map L M.omega M.omega ∧ M.Map X M.omega VX ∧
      M.Map Y M.omega VY ∧ M.Map P M.omega VP ∧ M.Map N M.omega VN ∧
      ∀ n, M.mem n M.omega → SortedLabelStage M k J (M.app L n) (M.app S n) (M.app O n)
        (M.app X n) (M.app Y n) (M.app P n) (M.app N n) ∧
        (∀ D, M.mem D (M.app N n) ↔ M.sub D (M.app Y n) ∧
          LargePull M (M.app X n) (M.app J (M.app L n)) (M.app P n) D) := by
  have q n (nw : M.mem n M.omega) : ∃ A B, PackStage M k M.omega J A B (M.app F n) := ⟨_,_,pack _ nw⟩
  obtain ⟨_,L,lm,l⟩ := packed_stage_field .length fm q
  obtain ⟨VX,X,xm,x⟩ := packed_stage_field .words fm q
  obtain ⟨VY,Y,ym,y⟩ := packed_stage_field .labels fm q
  obtain ⟨VP,P,pm,p⟩ := packed_stage_field .graph fm q
  obtain ⟨VN,N,nm,ν⟩ := packed_stage_field .measure fm q
  have shape n (nw : M.mem n M.omega) : M.mem (M.app L n) M.omega ∧
      DefLabelStage M k J (M.app S n) (M.app O n) (M.app L n)
        (M.app X n) (M.app Y n) (M.app P n) (M.app N n) := by
    obtain ⟨i,X',Y',p',ν',y',pν,z',iw,e₁,e₂,e₃,e₄,d⟩ := pack _ nw
    have get (s : StageField) : StageFieldRead M s (M.app F n) (s.value i X' Y' p' ν') :=
      ⟨i,X',Y',p',ν',pν,y',z',e₁,e₂,e₃,e₄,rfl⟩
    have el : M.app L n = i := stage_field_unique (l _ nw) (get .length)
    have ex : M.app X n = X' := stage_field_unique (x _ nw) (get .words)
    have ey : M.app Y n = Y' := stage_field_unique (y _ nw) (get .labels)
    have ep : M.app P n = p' := stage_field_unique (p _ nw) (get .graph)
    have eν : M.app N n = ν' := stage_field_unique (ν _ nw) (get .measure)
    rw [el,ex,ey,ep,eν]
    exact ⟨iw,d⟩
  refine ⟨VX,VY,VP,VN,L,X,Y,P,N,⟨lm.1,fun n nw => ⟨(shape _ nw).1,(lm.2 _ nw).2⟩⟩,
    xm,ym,pm,nm,fun n nw => ?_⟩
  obtain ⟨iw,d⟩ := shape _ nw
  obtain ⟨scope,X',x',fil⟩ := power _ iw
  have eq : X' = M.app X n := M.laws.ext _ _ (fun t => (x' t).trans (supportMap_iff.symm.trans (d.1 t).symm))
  rw [eq] at fil
  exact (label_stage_code_exact iw mJ fil scope).mp d

end IU13B1.Large
