import SharpActualEMCrossShift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- Even after enlarging the common parameter set to K, the changed
first name must actually be read by the disputed body. -/
theorem SharpEMFront.cross_observed (front : SharpEMFront V Y W i j n s t)
    (ab : sharpEMCrossPair V W K n s t a b)
    (cut : sharpEMCutFrame V A v W Q D F T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (diff : ¬ (V.atPair T p a ↔ V.atPair T p b)) :
    ∀ m, sharpEMBodyBound V d m → ∃ h, V.mem h m ∧ V.app a h = j ∧ V.app b h = i := by
  intro m bound
  apply Classical.byContradiction
  intro none
  have same (h) (hm : V.mem h m) : V.app a h = V.app b h := by
    rcases ab.2.2 _ (V.omega_ord.1 _ bound.1 _ hm) with ⟨e,_⟩|⟨u,un,x,y⟩
    · exact e
    by_cases z : u = V.empty
    · subst u
      exact (none ⟨h,hm,x.symm.trans front.hi,y.symm.trans front.lo⟩).elim
    exact x.symm.trans ((front.rest _ un z).trans y)
  have test := bound.2 _ _ _ _ _ _ _ cut.2 ab.1 ab.2.1 same
  apply diff
  rw [sharp_actual_em_quantifier_clause G cut.2 pc dc pd ab.1,
    sharp_actual_em_quantifier_clause G cut.2 pc dc pd ab.2.1]
  exact forall_congr' fun y => imp_congr_right (test y)

theorem SharpEMCrossMinimum.open_at (mn : SharpEMCrossMinimum G A Y W T j n s p)
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (cut : sharpEMCutFrame V A v W Q D F T)
    (f : sharpEMCutFrame V A i K O C E S)
    (front : SharpEMFront V Y W i j n s t) (ab : sharpEMCrossPair V W K n s t a b)
    (diff : ¬ (V.atPair T p a ↔ V.atPair T p b)) :
    ∃ d y, sharpEMCrossEscape G W K Q T n s t p d a b y ∨
      sharpEMCrossEscape G W K Q T n t s p d b a y := by
  have before := mn.before _ _ _ _ _ _ _ f front
  by_cases yes : V.atPair T p a
  · have no := fun h => diff ⟨fun _ => h,fun _ => yes⟩
    obtain ⟨d,y,out⟩ := sharp_actual_em_cross_oriented q G f cut front.base front.len
      front.upper front.lower mn.code ab before yes no
    exact ⟨d,y,.inl out⟩
  have bp := Classical.byContradiction fun no => diff (iff_of_false yes no)
  obtain ⟨d,y,out⟩ := sharp_actual_em_cross_oriented q G f cut front.base front.len
    front.lower front.upper mn.code ab.symm (fun c u v cc lt uv =>
      (before c v u cc lt uv.symm).symm) bp yes
  exact ⟨d,y,.inr out⟩

end IU13B2.Dyadic.InternalTree.Loom
