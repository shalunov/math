import SharpActualEMTailSound
import SharpActualEMPointWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A B a U O C E S g σ i j γ : V.obj}

/-- The row code is fixed before the choice of the marked cut. -/
theorem sharp_actual_em_shared_type (V : ZFCModel.{0}) (p : Formula) :
    ∃ c, ∀ A U C E S g σ, sharpEMTicketFrame V A U C E S → V.Map g V.omega U →
      typeTruth V C S g σ → (V.mem c σ ↔ sharpClassSat V.mem (fun z => V.mem z U)
        (sharpExternalEnv V g) p) := by
  obtain ⟨c,r⟩ := sharp_actual_em_uniform_ordinary_row V 0 p
  refine ⟨c,fun A U C E S g σ f gm t => ?_⟩
  obtain ⟨cc,read⟩ := r A U C E S f
  exact (t c).trans ((and_iff_right cc).trans (read _ gm))

private def noLast : Formula :=
  .all (.imp (.mem 0 3) (.imp (.all (.imp (.mem 0 4) (.imp (.mem 1 0) .bot))) .bot))

private theorem noLast_exact (tr : V.isTrans U) (oi : V.Ordinal i) (iu : V.mem i U)
    (s : Nat → V.obj) (e : s 2 = i) :
    sharpClassSat V.mem (fun z => V.mem z U) s noLast ↔
      ¬ ∃ j, V.mem j i ∧ i = V.succ j := by
  change (∀ x, V.mem x U → V.mem x (s 2) →
    ¬ ∀ y, V.mem y U → V.mem y (s 2) → ¬ V.mem x y) ↔ _
  rw [e]
  constructor
  · rintro h ⟨j,ji,eq⟩
    apply h j (tr _ iu _ ji) ji
    intro y _ yi jy
    rcases (V.mem_succ _ _).mp (eq ▸ yi) with yj|rfl
    · exact IU16410.not_self V _ ((ord_mem oi ji).1 _ yj _ jy)
    · exact IU16410.not_self V _ jy
  · intro lim x _ xi no
    rcases sharp_em_succ_le (ord_mem oi xi) oi xi with eq|si
    · exact lim ⟨x,xi,eq.symm⟩
    · exact no _ (tr _ iu _ si) si ((V.mem_succ _ _).mpr (.inr rfl))

theorem sharp_actual_em_point_limit_code (V : ZFCModel.{0}) :
    ∃ c, ∀ B γ σ i, sharpEMPoint V B (V.ordered γ σ) i →
      (V.mem c σ ↔ ¬ ∃ j, V.mem j i ∧ i = V.succ j) := by
  obtain ⟨c,read⟩ := sharp_actual_em_shared_type V noLast
  refine ⟨c,fun B γ σ i h => ?_⟩
  have oi := (sharp_actual_em_point_above h).2.2.1
  obtain ⟨_,_,a,U,O,C,E,S,g,eq,_,_,⟨oa,F,H,run,rfl,rfl,_⟩,frame,assn,t⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  have stages := sharp_actual_em_history_stages oa run.levels
  obtain ⟨_,_,rfl,fm,_⟩ := run.levels
  have ha : V.mem a (V.succ a) := (V.mem_succ _ _).mpr (.inr rfl)
  have tr := (stages a ha _ (fm.2 _ ha).2).1
  have e := assn.2.2.2.1
  exact (read _ _ _ _ _ _ _ frame assn.1 t).trans
    (noLast_exact tr oi (pair_domain assn.1 e).2 _ (map_at assn.1 e))

theorem sharp_actual_em_point_limit (h : sharpEMPoint V B (V.ordered γ σ) i)
    (k : sharpEMPoint V B (V.ordered γ σ) j)
    (lim : ¬ ∃ u, V.mem u i ∧ i = V.succ u) :
    ¬ ∃ u, V.mem u j ∧ j = V.succ u := by
  obtain ⟨_,read⟩ := sharp_actual_em_point_limit_code V
  exact (read _ _ _ _ k).mp ((read _ _ _ _ h).mpr lim)
end IU13B2.Dyadic.InternalTree.Loom
