import IU13BNativeMSRankRel

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def MeasureUnbounded (M : ZFCModel.{0}) (k U f : M.obj) : Prop :=
  ∀ d, M.mem d k → LargePred M U (fun a => ¬M.mem (M.app f a) d)

theorem original_measure_least_unbounded {k U : M.obj}
    (hU : Ultra M k U) (hk : M.Ordinal k) (hω : M.mem M.omega k) :
    ∃ f, M.Map f k k ∧ MeasureUnbounded M k U f ∧
      ∀ g, M.Map g k k → MeasureLess M U g f → ¬MeasureUnbounded M k U g := by
  obtain ⟨F,fs⟩ := M.map_space k k
  have maps f (hf : M.mem f F) := (fs f).mp hf
  obtain ⟨R,hr⟩ := measure_less_object hU maps
  have wf := measure_less_internal_wf hU hω maps hr
  obtain ⟨B,hB⟩ := M.cut F (push k (M.env U))
    (fun s => ∀ d, M.mem d (s 1) → ∃ Y, M.mem Y (s 2) ∧
      ∀ a, M.mem a Y → ∃ i, M.atPair (s 0) a i ∧ ¬M.mem i d) (by sets16410)
  change ∀ f, M.mem f B ↔ M.mem f F ∧ ∀ d, M.mem d k →
    ∃ Y, M.mem Y U ∧ ∀ a, M.mem a Y → ∃ i, M.atPair f a i ∧ ¬M.mem i d at hB
  have ub f (hf : M.mem f F) :
      M.mem f B ↔ MeasureUnbounded M k U f := by
    constructor
    · intro h d hd
      obtain ⟨Y,hY,p⟩ := ((hB f).mp h).2 _ hd
      exact ⟨Y,hY,fun a ha => by
        obtain ⟨i,hi,ni⟩ := p _ ha
        exact (map_at (maps _ hf) hi).symm ▸ ni⟩
    · intro h
      refine (hB _).mpr ⟨hf,fun d hd => ?_⟩
      obtain ⟨Y,hY,p⟩ := h _ hd
      exact ⟨Y,hY,fun a ha => ⟨_,((maps _ hf).2 _ (hU.sets _ hY _ ha)).2,p _ ha⟩⟩
  obtain ⟨I,hI⟩ := M.relate k k (M.env k) (fun s => s 0 = s 1) (by sets16410)
  change M.Rel k k I (fun i j => i = j) at hI
  obtain ⟨im,iv⟩ := hI.map (fun i hi => ⟨i,hi,rfl,fun _ _ e => e.symm⟩)
  have idmem := (fs I).mpr im
  have idU : MeasureUnbounded M k U I := by
    intro d hd
    obtain ⟨Y,hY,hy⟩ := ultra_tail hU hk hd
    exact ⟨Y,hY,fun a ha => (by change ¬M.mem (M.app I a) d; rw [←iv _ (hU.sets _ hY _ ha)]; exact hy _ ha)⟩
  obtain ⟨f,hf,least⟩ := wf B (fun x hx => ((hB x).mp hx).1)
    ⟨I,(ub _ idmem).mpr idU⟩
  have fF := ((hB f).mp hf).1
  exact ⟨f,maps _ fF,(ub _ fF).mp hf,fun g hg less hu => by
    have gF := (fs g).mpr hg
    exact least _ ((ub _ gF).mpr hu) ((hr.2 _ _ gF fF).mpr less)⟩

end IU13B1.Large
