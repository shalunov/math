import ReadPrune

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
variable {k A G R T D H I a J b q L S U : V}


theorem reading_pruned (rd : z.model.Reading A G R) : ∃ X W j O, z.model.Pruned R X W j O := by
  let M := z.ops
  let h := z.model
  obtain ⟨k,hk,big⟩ := rd.large
  let l := M.succ (M.succ k)
  have hl := h.ind.2 _ (h.ind.2 _ hk)
  obtain ⟨X,tree⟩ := h.node_tree
  obtain ⟨W,sk⟩ := h.make_sketch rd hl
  obtain ⟨D,fd,ed⟩ := h.projected_table rd
  let p := fun j P => ∀ B, M.App D j B → ∀ t, M.E t B → ¬ M.App W j t → M.E t P
  have tot (j a) (hj : E j M.N) (s : M.AddTrace l j a) :
      ∃ P, h.PrefixCap (M.succ a) h.tape P ∧ p j P := by
    obtain ⟨P,cp,miss⟩ := sk.miss j a hj s
    exact ⟨P,cp,fun _ e _ t => miss _ ((ed _ _ e _).mp t)⟩
  obtain ⟨P,cp,ep⟩ := z.prefix_spill hl p (by unfold p; zf_form) tot
  have miss (j x) (e : h.Projected R j x) (no : ¬ M.App W j x) : M.E x P := by
    have hj : M.E j M.N := by
      obtain ⟨_,_,_,d,_⟩ := e
      exact h.node_nat d
    obtain ⟨B,_,jb,_⟩ := fd.2 _ hj
    obtain ⟨_,sp,m⟩ := ep j hj
    exact sp _ (m _ jb _ ((ed _ _ jb _).mpr e) no)
  let q := fun j Q => ∀ t, M.E t h.tape → Ops.Model.Dead (M:=M) X W P j t → M.E t Q
  have tot' (j a) (hj : E j M.N) (s : M.AddTrace l j a) :
      ∃ Q, h.PrefixCap (M.succ a) h.tape Q ∧ q j Q := by
    obtain ⟨C,ec⟩ := h.sep h.tape (Ops.Model.Dead (M:=M) X W P j)
      (by unfold Ops.Model.Dead; zf_form)
    have cc := h.dead_closed tree sk.windows (h.cap_open cp) hj ec
    have dis (x) (xc : M.E x C) : ¬ h.Projected R j x := by
      rintro ⟨n,y,t,d,a'⟩
      obtain ⟨_,_,np,none⟩ := (ec _).mp xc
      obtain ⟨c,_,d'⟩ := h.node_exists (h.ind.2 _ d.1) d.2.1
      exact np (miss c x ⟨_,y,t,d',a'⟩ (none c ((tree _ _).mpr ⟨n,y,d,d'⟩)))
    obtain ⟨Q,cq,sq⟩ := sk.thin j a hj s C cc (fun _ e => ((ec _).mp e).2.1) dis
    exact ⟨Q,cq,fun _ ht e => sq _ ((ec _).mpr ⟨ht,e⟩)⟩
  obtain ⟨Q,cq,eq⟩ := z.prefix_spill hl q (by unfold q Ops.Model.Dead; zf_form) tot'
  refine ⟨X,W,h.sketch_prune rd hk big tree sk cp miss cq ?_⟩
  intro j x hj hx dead
  obtain ⟨_,sub,e⟩ := eq j hj
  exact sub _ (e _ hx dead)

end
end IU872.ZF.ZFAD

