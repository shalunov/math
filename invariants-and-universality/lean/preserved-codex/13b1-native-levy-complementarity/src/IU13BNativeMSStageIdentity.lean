import IU13BNativeMSBadTestMeet

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_sort_is_literal {A B i j f g : M.obj}
    (oi : M.Ordinal i) (oj : M.Ordinal j)
    (fm : M.Map f A i) (fi : M.InjOn f A) (fo : M.Onto f A i)
    (gm : M.Map g A j) (go : M.Onto g A j)
    (fl : ∀ a b, M.mem a A → M.mem b A →
      (M.mem (M.app f a) (M.app f b) ↔ M.atPair B a b))
    (gl : ∀ a b, M.mem a A → M.mem b A →
      (M.mem (M.app g a) (M.app g b) ↔ M.atPair B a b)) :
    i = j ∧ ∀ a, M.mem a A → M.app f a = M.app g a := by
  obtain ⟨r,rm,_,_,rf⟩ := inverse fm fi fo
  obtain ⟨h,hm,p⟩ := internal_map_compose rm gm
  have hr a (aA : M.mem a A) : M.app h (M.app f a) = M.app g a := by
    rw [p _ (fm.2 _ aA).1,rf _ aA]
  have ho : M.Onto h i j := by
    intro y yj
    obtain ⟨a,aA,ga⟩ := go _ yj
    exact ⟨_, (fm.2 _ aA).1,(hr _ aA).trans ga⟩
  have laws a b (ai : M.mem a i) (bi : M.mem b i) :
      M.mem (M.app h a) (M.app h b) ↔ M.mem a b := by
    obtain ⟨aa,aA,rfl⟩ := fo _ ai
    obtain ⟨bb,bA,rfl⟩ := fo _ bi
    rw [hr _ aA,hr _ bA,gl _ _ aA bA,fl _ _ aA bA]
  obtain ⟨e,id⟩ := ordinal_iso_literal_identity oi oj hm ho laws
  exact ⟨e,fun a aA => (id _ (fm.2 _ aA).1).symm.trans (hr _ aA)⟩

theorem sorted_stage_is_literal {k J A B i j X X' Y Y' p p' ν ν' : M.obj}
    (oi : M.Ordinal i) (oj : M.Ordinal j)
    (s : SortedLabelStage M k J i A B X Y p ν)
    (t : SortedLabelStage M k J j A B X' Y' p' ν')
    (u : ∀ D, M.mem D ν ↔ M.sub D Y ∧ LargePull M X (M.app J i) p D)
    (u' : ∀ D, M.mem D ν' ↔ M.sub D Y' ∧ LargePull M X' (M.app J j) p' D) :
    i = j ∧ X = X' ∧ Y = Y' ∧ p = p' ∧ ν = ν' := by
  obtain ⟨f,fm,fi,fo,fl,fr⟩ := s.sort
  obtain ⟨g,gm,_,go,gl,gr⟩ := t.sort
  obtain ⟨rfl,e⟩ := finite_sort_is_literal oi oj fm fi fo gm go fl gl
  have xx : X = X' := M.laws.ext _ _ (fun x => (s.words x).trans (t.words x).symm)
  have yy : Y = Y' := M.laws.ext _ _ (fun y => (s.labels y).trans (t.labels y).symm)
  subst X'
  subst Y'
  have pp : p = p' := by
    apply model_word_eq_of_eval s.labelMap t.labelMap
    intro a ax
    have hx := (s.labels _).mp (s.labelMap.2 _ ax).1
    have hy := (t.labels _).mp (t.labelMap.2 _ ax).1
    apply model_word_eq_of_eval hx hy
    intro z za
    rw [fr _ ax _ za,gr _ ax _ za,e _ za]
  subst p'
  exact ⟨rfl,rfl,rfl,rfl,M.laws.ext _ _ (fun D => (u D).trans (u' D).symm)⟩

end IU13B1.Large
