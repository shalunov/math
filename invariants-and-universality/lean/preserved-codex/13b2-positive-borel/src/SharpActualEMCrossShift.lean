import SharpActualEMCrossProfile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

theorem SharpEMCrossMinimum.profile (mn : SharpEMCrossMinimum G A Y W T j n s p)
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (cut : sharpEMCutFrame V A v W Q D F T)
    (f : sharpEMCutFrame V A i K O C E S)
    (front : SharpEMFront V Y W i j n s t) (ab : sharpEMCrossPair V W K n s t a b)
    (diff : ¬ (V.atPair T p a ↔ V.atPair T p b)) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d) :
    sharpEMCrossProfile G A Y W Q T i j n s t a b p d := by
  intro l ly il lj Z _ _ _ _ g
  obtain ⟨u,r,step,rest,ar,same⟩ := mn.shift q cut f g front ab ly il lj
  have high := (sharp_actual_em_quantifier_clause G cut.2 mn.code dc pd ab.1).mp
  have low := (sharp_actual_em_quantifier_clause G cut.2 mn.code dc pd ar.2.1).mp
  have eq := same p mn.code
  have zw := sharp_actual_em_cut_sub g cut (q.ord ly).2.2.1
  have inside (x) (xz : V.mem x Z) :
      sharpEMInst V W T d a x ∧ sharpEMInst V W T d r x := by
    have xw := zw _ xz
    have test := mn.instances g step ar dc pd xw xw (.inl ⟨rfl,xz⟩)
    by_cases yes : V.atPair T p a
    · exact ⟨high yes x xw,test.mp (high yes x xw)⟩
    have bp := Classical.byContradiction fun no => diff (iff_of_false yes no)
    have hit := low (eq.mp bp) x xw
    exact ⟨test.mpr hit,hit⟩
  refine ⟨u,r,step,rest,ar,same,inside,?_⟩
  intro no
  have yes := Classical.byContradiction fun miss => diff (iff_of_false miss no)
  obtain ⟨y,fail⟩ := (sharp_actual_em_negative_domain G cut mn.code dc pd ar.2.1).mpr
    (fun hit => no (eq.mpr hit))
  refine ⟨y,fail,fun yz => fail.2.1 (inside y yz).2,?_⟩
  intro h hn hy
  have sw := (step.upper.1.2 _ hn).1
  exact fail.2.1 ((mn.instances g step ar dc pd sw fail.1 (.inr ⟨h,hn,rfl,hy⟩)).mp
    (high yes _ sw))

theorem sharpEMCrossProfile.upper (profile : sharpEMCrossProfile G A Y W Q T i j n s t a b p d)
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (f : sharpEMCutFrame V A i K O C E S)
    (bad : sharpEMCrossEscape G W K Q T n t s p d b a y) :
    ∀ l, V.mem l Y → V.mem l j → ∀ Z O C E S,
      sharpEMCutFrame V A l Z O C E S → ¬ V.mem y Z := by
  intro l ly lj Z _ _ _ _ g yz
  rcases sharp_actual_em_receiver_compare f.1.1 (q.ord ly).1 with eq|il|li
  · subst l
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique f g
    exact bad.outside.1 yz
  · obtain ⟨_,_,_,_,_,_,inside,_⟩ := profile l ly (.inr il) lj _ _ _ _ _ g
    exact bad.failed (inside y yz).1
  · exact bad.outside.1 (sharp_actual_em_cut_sub g f li _ yz)

end IU13B2.Dyadic.InternalTree.Loom
