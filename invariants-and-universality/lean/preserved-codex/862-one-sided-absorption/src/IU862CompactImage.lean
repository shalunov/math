import IU862Strict

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

/-- Test escape from a compact image by the internally indexed cover of
points whose images already differ on a finite prefix. -/
theorem closed_image {K f : M.obj} (s : M.sub K (C M))
    (c : ModelOpen M (ClopenDiff M (C M) K))
    (m : Maps M (C M) (C M) f)
    (o : ∀ E, ModelOpen M E → ModelOpen M (inv M (C M) f E)) :
    ∃ H, M.mem H (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) H) ∧
      ∀ t, M.mem t H ↔ ∃ x, M.mem x K ∧ read M f x = t := by
  obtain ⟨H,h⟩ := sep (C M) (D.ex (r := fun a x => M.mem x K ∧ read M f x = a)
    (((V.last (base M)).mem (V.const K)).and (((V.const f).rd (V.last (base M))).eq (V.root M).up)))
  have eq (t) : M.mem t H ↔ ∃ x, M.mem x K ∧ read M f x = t :=
    (h t).trans ⟨And.right,fun ⟨x,hx,e⟩ => ⟨e ▸ m.2 x (s _ hx),x,hx,e⟩⟩
  have closed : TapeOpen M (fun x => ¬ M.mem x.v K) := by
    intro x hx
    obtain ⟨n,t⟩ := c.2 x ((clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨x,rfl⟩,hx⟩)
    exact ⟨n,fun y hy => ((clopenDiff_spec _ _ _).mp (t y hy)).2⟩
  have co : ModelOpen M (ClopenDiff M (C M) H) := by
    refine ⟨tapeDiff_sub (fun _ e => e),?_⟩
    intro x hx
    let F := fun i => inv M (C M) f (ClopenDiff M (C M) (TapeCylinder M (asN M i) x))
    have d : V (base M) F :=
      vPreim f (vClopenDiff (V.const _) (rvTapeCylinder (Num.norm (V.root M)) (RV.const x)))
    let G := InternalGraph M M.omega F
    have readG (i : N M) :
        read M G i.v = inv M (C M) f (ClopenDiff M (C M) (TapeCylinder M i x)) := by
      rw [show read M G i.v = F i.v from at_read (internal_graph_spec d) i.ok]
      unfold F
      rw [asN_v]
    have opens (i : N M) : TapeOpen M (fun y => M.mem y.v (read M G i.v)) := by
      rw [readG]
      apply (o _ ⟨tapeDiff_sub (fun _ e => e),?_⟩).2
      intro y hy
      obtain ⟨j,p⟩ := tapeLocal_closed (tapeCylinder_clopen i x).2.choose_spec y
        ((clopenDiff_spec _ _ _).mp hy).2
      exact ⟨j,fun z hz => (clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨z,rfl⟩,p z hz⟩⟩
    have cover (y : Real M) (hy : M.mem y.v K) : ∃ i : N M, M.mem y.v (read M G i.v) := by
      obtain ⟨r,e⟩ := (C_spec _).mp (m.2 _ (s _ hy))
      apply Classical.byContradiction
      intro no
      apply ((clopenDiff_spec _ _ _).mp hx).2
      apply (eq _).mpr
      refine ⟨y.v,hy,e.trans (congrArg Real.v (Real.by_bit ?_))⟩
      intro j
      have yes : M.mem r.v (TapeCylinder M (S j) x) := by
        apply Classical.byContradiction
        intro ne
        apply no
        refine ⟨S j,?_⟩
        rw [readG,inv_spec,e,clopenDiff_spec]
        exact ⟨s _ hy,(C_spec _).mpr ⟨r,rfl⟩,ne⟩
      rw [tapeCylinder_spec,view_eq] at yes
      exact (yes.2 j (next _)).symm
    obtain ⟨k,p⟩ := compact_countable_open_cover closed opens cover
    refine ⟨k,fun y hy => (clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨y,rfl⟩,?_⟩⟩
    intro hH
    obtain ⟨t,ht,e⟩ := (eq _).mp hH
    obtain ⟨r,rfl⟩ := (C_spec _).mp (s _ ht)
    obtain ⟨i,l,hi⟩ := p r ht
    rw [readG,inv_spec,e,clopenDiff_spec,tapeCylinder_spec,view_eq] at hi
    exact hi.2.2 ⟨(C_spec _).mpr ⟨y,rfl⟩,fun j a => hy j ((total k j).resolve_left fun t => nlt (ll (.inr l) t) a)⟩
  have double : ClopenDiff M (C M) (ClopenDiff M (C M) H) = H := by
    apply M.ext
    intro x
    rw [clopenDiff_spec,clopenDiff_spec]
    exact ⟨fun a => Classical.byContradiction (fun b => a.2 ⟨a.1,b⟩),
      fun b => ⟨((h _).mp b).1,fun a => a.2 b⟩⟩
  exact ⟨H,double ▸ (actualBorel_sigma M).2.2.1 _ (actualBorel_open co),co,eq⟩

end IU862.Native.Bridge
end
