import IU13BNativeMSFiniteRoster

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_kb_cut_sort {Q R d n A B : M.obj}
    (nw : M.mem n M.omega) (dm : M.Map d Q M.omega) (di : M.InjOn d Q)
    (nc : NumberCut M Q d n A) (oc : OrderCut M R A B)
    (r : M.Rel Q Q R (KBLtWord M))
    (tot : ∀ a b, M.mem a Q → M.mem b Q → a = b ∨ M.atPair R a b ∨ M.atPair R b a) :
    ∃ i f, M.mem i M.omega ∧ M.Map f A i ∧ M.InjOn f A ∧ M.Onto f A i ∧
      ∀ a b, M.mem a A → M.mem b A →
        (M.mem (M.app f a) (M.app f b) ↔ M.atPair B a b) := by
  have shape a b : M.atPair B a b ↔ M.mem a A ∧ M.mem b A ∧ M.atPair R a b := by
    constructor
    · intro e
      obtain ⟨x,y,xA,yA,p,h⟩ := (oc _).mp e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p
      exact ⟨xA,yA,h⟩
    · exact fun ⟨aa,ba,ab⟩ => (oc _).mpr ⟨_,_,aa,ba,rfl,ab⟩
  have aq a (aa : M.mem a A) := ((nc a).mp aa).1
  exact internal_finite_order_sort nw (number_cut_small dm di nc)
    (fun a aa h => kb_word_irrefl a ((r.2 _ _ (aq _ aa) (aq _ aa)).mp ((shape _ _).mp h).2.2))
    (fun a b c ab bc => by
      obtain ⟨aa,ba,E⟩ := (shape _ _).mp ab
      obtain ⟨_,ca,F⟩ := (shape _ _).mp bc
      exact (shape _ _).mpr ⟨aa,ca,(r.2 _ _ (aq _ aa) (aq _ ca)).mpr
        (kb_word_trans ((r.2 _ _ (aq _ aa) (aq _ ba)).mp E) ((r.2 _ _ (aq _ ba) (aq _ ca)).mp F))⟩)
    (fun a b aa ba => by
      rcases tot _ _ (aq _ aa) (aq _ ba) with e|e|e
      · exact .inl e
      · exact .inr (.inl ((shape _ _).mpr ⟨aa,ba,e⟩))
      · exact .inr (.inr ((shape _ _).mpr ⟨ba,aa,e⟩)))
    (fun a b ab => ⟨((shape a b).mp ab).1,((shape a b).mp ab).2.1⟩)

theorem exact_sorted_label_stage {κ J Q R d n A B : M.obj} (nw : M.mem n M.omega)
    (dm : M.Map d Q M.omega) (di : M.InjOn d Q)
    (nc : NumberCut M Q d n A) (oc : OrderCut M R A B)
    (r : M.Rel Q Q R (KBLtWord M))
    (tot : ∀ a b, M.mem a Q → M.mem b Q → a = b ∨ M.atPair R a b ∨ M.atPair R b a)
    (power : ∀ i, M.mem i M.omega → PowerScope M i κ (M.app J i) ∧
      LargePred M (M.app J i) (IncreasingWord M i) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t i κ) ∧ PowerFilter M X (M.app J i)) :
    ∃ i X Y p ν, M.mem i M.omega ∧ SortedLabelStage M κ J i A B X Y p ν ∧
      (∀ D, M.mem D ν ↔ M.sub D Y ∧ LargePull M X (M.app J i) p D) := by
  obtain ⟨i,f,iw,fm,fi,fo,edge⟩ := finite_kb_cut_sort nw dm di nc oc r tot
  obtain ⟨scope,inc,X,x,fil⟩ := power _ iw
  obtain ⟨Y,p,ν,y,pm,read,hν,mass,_⟩ := finite_order_label_measure fm x fil scope inc
    (fun a b ha hb ab => (edge _ _ ha hb).mpr ab)
  exact ⟨i,X,Y,p,ν,iw,⟨⟨f,fm,fi,fo,edge,read⟩,x,y,pm,mass⟩,hν⟩

end IU13B1.Large
